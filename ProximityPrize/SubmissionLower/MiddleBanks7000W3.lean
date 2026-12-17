import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win3.o0: S=96, D=131, w=41, t=40, u=18, g=0, A=282019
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
private theorem row_o0_ok : rowCheck win3.lo win3.hi 1 (win3.ones 0) = true := by
  change rowCheck 2101 2400 1 ⟨96, 131, 41, 40, 18, 0, 282019⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win3.o1: S=105, D=143, w=45, t=44, u=20, g=1, A=47129
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526]
private theorem hMF_o1 : cFastB 45 44 20 188 44 45 = 545 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 545 = 23 := by decide +kernel
private theorem hML_o1 : buildCMid 45 44 20 188 (nmin (143 + 1) 44) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 545 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 143 45 44 20 = (66240, 5454880, 1913720) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 105 45 44 20 80 64 0 = 593978 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 105 45 44 20 64 0 593978 = 2028908 := by decide +kernel
private theorem hTR_o1 : triRankFastB 105 143 45 44 20 = 2028908 := by
  apply triRankFastB_of_chunk
  rw [show 143 + 1 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 143 45 44 20 188 1 23 cML_o1 rIL_o1 545 40 193 0 0 = (740551, 3722073) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 143 45 44 20 188 1 23 cML_o1 rIL_o1 545 40 153 740551 3722073 = (3013587, 38827424) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 143 45 44 20 188 1 23 cML_o1 rIL_o1 545 40 113 3013587 38827424 = (4547809, 114141983) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 143 45 44 20 188 1 23 cML_o1 rIL_o1 545 40 73 4547809 114141983 = (5213610, 171716951) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 143 45 44 20 188 1 23 cML_o1 rIL_o1 545 40 33 5213610 171716951 = (5271499, 178513306) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 143 45 44 20 188 1 23 cML_o1 rIL_o1 545 33 0 5271499 178513306 = (5271499, 178513306) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 143 45 44 20 188 1 = (5271499, 178513306) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 45 + 188 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win3.lo win3.hi 1 (win3.ones 1) = true := by
  change rowCheck 2101 2400 1 ⟨105, 143, 45, 44, 20, 1, 47129⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win3.o2: S=117, D=159, w=50, t=50, u=22, g=2, A=3174
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 436, 457, 477, 496, 514, 531, 547, 562, 576, 589, 601, 612, 622, 631, 639, 646, 652, 657, 661, 664, 666]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641]
private theorem hMF_o2 : cFastB 50 50 22 209 50 50 = 667 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 667 = 25 := by decide +kernel
private theorem hML_o2 : buildCMid 50 50 22 209 (nmin (159 + 1) 50) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 667 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 159 50 50 22 = (90045, 8246121, 2892342) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 117 50 50 22 80 80 0 = 655697 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 117 50 50 22 80 0 655697 = 3078836 := by decide +kernel
private theorem hTR_o2 : triRankFastB 117 159 50 50 22 = 3078836 := by
  apply triRankFastB_of_chunk
  rw [show 159 + 1 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 159 50 50 22 209 2 25 cML_o2 rIL_o2 667 40 219 0 0 = (829801, 4995709) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 159 50 50 22 209 2 25 cML_o2 rIL_o2 667 40 179 829801 4995709 = (3892919, 50337715) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 159 50 50 22 209 2 25 cML_o2 rIL_o2 667 40 139 3892919 50337715 = (6215043, 157880303) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 159 50 50 22 209 2 25 cML_o2 rIL_o2 667 40 99 6215043 157880303 = (7471268, 264426003) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 159 50 50 22 209 2 25 cML_o2 rIL_o2 667 40 59 7471268 264426003 = (7762028, 299021725) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 159 50 50 22 209 2 25 cML_o2 rIL_o2 667 40 19 7762028 299021725 = (7762284, 299061001) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 159 50 50 22 209 2 25 cML_o2 rIL_o2 667 19 0 7762284 299061001 = (7762284, 299061001) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 159 50 50 22 209 2 = (7762284, 299061001) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 50 + 209 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win3.lo win3.hi 1 (win3.ones 2) = true := by
  change rowCheck 2101 2400 1 ⟨117, 159, 50, 50, 22, 2, 3174⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win3.o3: S=127, D=173, w=55, t=54, u=23, g=3, A=3466
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 539, 561, 582, 602, 621, 639, 656, 672, 687, 701, 714, 726, 737, 747, 756, 764, 771, 777, 782, 786, 789]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766]
private theorem hMF_o3 : cFastB 55 54 23 228 54 55 = 791 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 791 = 28 := by decide +kernel
private theorem hML_o3 : buildCMid 55 54 23 228 (nmin (173 + 1) 54) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 791 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 173 55 54 23 = (115909, 11563362, 4071839) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 127 55 54 23 80 94 0 = 706433 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 127 55 54 23 80 14 706433 = 4213360 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 127 55 54 23 14 0 4213360 = 4279020 := by decide +kernel
private theorem hTR_o3 : triRankFastB 127 173 55 54 23 = 4279020 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 173 55 54 23 228 3 28 cML_o3 rIL_o3 791 40 243 0 0 = (907151, 6364867) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 173 55 54 23 228 3 28 cML_o3 rIL_o3 791 40 203 907151 6364867 = (4737278, 62145780) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 173 55 54 23 228 3 28 cML_o3 rIL_o3 791 40 163 4737278 62145780 = (7948087, 202493248) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 173 55 54 23 228 3 28 cML_o3 rIL_o3 791 40 123 7948087 202493248 = (9899067, 363513288) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 173 55 54 23 228 3 28 cML_o3 rIL_o3 791 40 83 9899067 363513288 = (10614597, 448785424) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 173 55 54 23 228 3 28 cML_o3 rIL_o3 791 40 43 10614597 448785424 = (10648582, 453909908) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 173 55 54 23 228 3 28 cML_o3 rIL_o3 791 40 3 10648582 453909908 = (10648582, 453909908) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 173 55 54 23 228 3 28 cML_o3 rIL_o3 791 3 0 10648582 453909908 = (10648582, 453909908) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 173 55 54 23 228 3 = (10648582, 453909908) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 55 + 228 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win3.lo win3.hi 1 (win3.ones 3) = true := by
  change rowCheck 2101 2400 1 ⟨127, 173, 55, 54, 23, 3, 3466⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win3.o4: S=131, D=178, w=57, t=56, u=25, g=4, A=7362
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 558, 582, 605, 627, 648, 668, 687, 705, 722, 738, 753, 767, 780, 792, 803, 813, 822, 830, 837, 843, 848, 852, 855]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840]
private theorem hMF_o4 : cFastB 57 56 25 235 56 57 = 857 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 857 = 29 := by decide +kernel
private theorem hML_o4 : buildCMid 57 56 25 235 (nmin (178 + 1) 56) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 857 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 178 57 56 25 = (129007, 13255207, 4721068) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 131 57 56 25 80 99 0 = 755253 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 131 57 56 25 80 19 755253 = 4764674 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 131 57 56 25 19 0 4764674 = 4920949 := by decide +kernel
private theorem hTR_o4 : triRankFastB 131 178 57 56 25 = 4920949 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 178 57 56 25 235 4 29 cML_o4 rIL_o4 857 40 252 0 0 = (930951, 7461774) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 178 57 56 25 235 4 29 cML_o4 rIL_o4 857 40 212 930951 7461774 = (5090372, 70351864) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 178 57 56 25 235 4 29 cML_o4 rIL_o4 857 40 172 5090372 70351864 = (8710995, 228387717) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 178 57 56 25 235 4 29 cML_o4 rIL_o4 857 40 132 8710995 228387717 = (10968255, 414632437) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 178 57 56 25 235 4 29 cML_o4 rIL_o4 857 40 92 10968255 414632437 = (11874021, 522988091) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 178 57 56 25 235 4 29 cML_o4 rIL_o4 857 40 52 11874021 522988091 = (11940035, 532988043) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 178 57 56 25 235 4 29 cML_o4 rIL_o4 857 40 12 11940035 532988043 = (11940035, 532988043) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 178 57 56 25 235 4 29 cML_o4 rIL_o4 857 12 0 11940035 532988043 = (11940035, 532988043) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 178 57 56 25 235 4 = (11940035, 532988043) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 57 + 235 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win3.lo win3.hi 1 (win3.ones 4) = true := by
  change rowCheck 2101 2400 1 ⟨131, 178, 57, 56, 25, 4, 7362⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win3.o5: S=143, D=195, w=61, t=60, u=26, g=5, A=4383
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 647, 672, 696, 719, 741, 762, 782, 801, 819, 836, 852, 867, 881, 894, 906, 917, 927, 936, 944, 951, 957, 962, 966, 969]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947]
private theorem hMF_o5 : cFastB 61 60 26 256 60 61 = 971 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 971 = 31 := by decide +kernel
private theorem hML_o5 : buildCMid 61 60 26 256 (nmin (195 + 1) 60) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 971 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 195 61 60 26 = (160731, 18038430, 6283395) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 143 61 60 26 80 116 0 = 745470 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 143 61 60 26 80 36 745470 = 5717699 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 143 61 60 26 36 0 5717699 = 6684452 := by decide +kernel
private theorem hTR_o5 : triRankFastB 143 195 61 60 26 = 6684452 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 80 + 116 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 116 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 195 61 60 26 256 5 31 cML_o5 rIL_o5 971 40 277 0 0 = (1026151, 9246949) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 195 61 60 26 256 5 31 cML_o5 rIL_o5 971 40 237 1026151 9246949 = (6020850, 85705092) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 195 61 60 26 256 5 31 cML_o5 rIL_o5 971 40 197 6020850 85705092 = (10782942, 285346771) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 195 61 60 26 256 5 31 cML_o5 rIL_o5 971 40 157 10782942 285346771 = (14008722, 545957491) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 195 61 60 26 256 5 31 cML_o5 rIL_o5 971 40 117 14008722 545957491 = (15681512, 745403435) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 195 61 60 26 256 5 31 cML_o5 rIL_o5 971 40 77 15681512 745403435 = (16026922, 798460589) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 195 61 60 26 256 5 31 cML_o5 rIL_o5 971 40 37 16026922 798460589 = (16027025, 798480241) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 195 61 60 26 256 5 31 cML_o5 rIL_o5 971 37 0 16027025 798480241 = (16027025, 798480241) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 195 61 60 26 256 5 = (16027025, 798480241) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 61 + 256 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win3.lo win3.hi 1 (win3.ones 5) = true := by
  change rowCheck 2101 2400 1 ⟨143, 195, 61, 60, 26, 5, 4383⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win3.o6: S=148, D=201, w=64, t=63, u=27, g=6, A=9009
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 686, 713, 739, 764, 788, 811, 833, 854, 874, 893, 911, 928, 944, 959, 973, 986, 998, 1009, 1019, 1028, 1036, 1043, 1049, 1054, 1058, 1061]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059]
private theorem hMF_o6 : cFastB 64 63 27 265 63 64 = 1063 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1063 = 32 := by decide +kernel
private theorem hML_o6 : buildCMid 64 63 27 265 (nmin (201 + 1) 63) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1063 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 201 64 63 27 = (180742, 20955549, 7402656) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 148 64 63 27 80 122 0 = 820704 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 148 64 63 27 80 42 820704 = 6307512 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 148 64 63 27 42 0 6307512 = 7796476 := by decide +kernel
private theorem hTR_o6 : triRankFastB 148 201 64 63 27 = 7796476 := by
  apply triRankFastB_of_chunk
  rw [show 201 + 1 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 201 64 63 27 265 6 32 cML_o6 rIL_o6 1063 40 289 0 0 = (1055901, 10569795) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 201 64 63 27 265 6 32 cML_o6 rIL_o6 1063 40 249 1055901 10569795 = (6457369, 95824852) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 201 64 63 27 265 6 32 cML_o6 rIL_o6 1063 40 209 6457369 95824852 = (11905238, 319318250) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 201 64 63 27 265 6 32 cML_o6 rIL_o6 1063 40 169 11905238 319318250 = (15679218, 620219190) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 201 64 63 27 265 6 32 cML_o6 rIL_o6 1063 40 129 15679218 620219190 = (17752437, 865824827) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 201 64 63 27 265 6 32 cML_o6 rIL_o6 1063 40 89 17752437 865824827 = (18289677, 948551612) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 201 64 63 27 265 6 32 cML_o6 rIL_o6 1063 40 49 18289677 948551612 = (18293737, 949316506) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 201 64 63 27 265 6 32 cML_o6 rIL_o6 1063 40 9 18293737 949316506 = (18293737, 949316506) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 201 64 63 27 265 6 32 cML_o6 rIL_o6 1063 9 0 18293737 949316506 = (18293737, 949316506) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 201 64 63 27 265 6 = (18293737, 949316506) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 64 + 265 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win3.lo win3.hi 1 (win3.ones 6) = true := by
  change rowCheck 2101 2400 1 ⟨148, 201, 64, 63, 27, 6, 9009⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win3.o7: S=154, D=209, w=66, t=63, u=30, g=7, A=147266
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 712, 741, 769, 796, 822, 847, 871, 894, 916, 937, 957, 976, 994, 1011, 1027, 1042, 1056, 1069, 1081, 1092, 1102, 1111, 1119, 1126, 1132, 1137]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106]
private theorem hMF_o7 : cFastB 66 63 30 275 63 66 = 1141 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1141 = 33 := by decide +kernel
private theorem hML_o7 : buildCMid 66 63 30 275 (nmin (209 + 1) 63) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1141 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 209 66 63 30 = (202147, 24334723, 8587505) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 154 66 63 30 80 130 0 = 838108 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 154 66 63 30 80 50 838108 = 6701530 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 154 66 63 30 50 0 6701530 = 9097980 := by decide +kernel
private theorem hTR_o7 : triRankFastB 154 209 66 63 30 = 9097980 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 209 66 63 30 275 7 33 cML_o7 rIL_o7 1141 40 301 0 0 = (1097551, 12082719) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 209 66 63 30 275 7 33 cML_o7 rIL_o7 1141 40 261 1097551 12082719 = (6939444, 107708733) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 209 66 63 30 275 7 33 cML_o7 rIL_o7 1141 40 221 6939444 107708733 = (13123665, 360282407) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 209 66 63 30 275 7 33 cML_o7 rIL_o7 1141 40 181 13123665 360282407 = (17513645, 709500327) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 209 66 63 30 275 7 33 cML_o7 rIL_o7 1141 40 141 17513645 709500327 = (20078025, 1013457447) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 209 66 63 30 275 7 33 cML_o7 rIL_o7 1141 40 101 20078025 1013457447 = (20911166, 1142570427) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 209 66 63 30 275 7 33 cML_o7 rIL_o7 1141 40 61 20911166 1142570427 = (20938010, 1147617349) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 209 66 63 30 275 7 33 cML_o7 rIL_o7 1141 40 21 20938010 1147617349 = (20938010, 1147617349) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 209 66 63 30 275 7 33 cML_o7 rIL_o7 1141 21 0 20938010 1147617349 = (20938010, 1147617349) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 209 66 63 30 275 7 = (20938010, 1147617349) := by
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
private theorem row_o7_ok : rowCheck win3.lo win3.hi 1 (win3.ones 7) = true := by
  change rowCheck 2101 2400 1 ⟨154, 209, 66, 63, 30, 7, 147266⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win3.o8: S=179, D=243, w=77, t=76, u=35, g=11, A=35966
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 953, 987, 1020, 1052, 1083, 1113, 1142, 1170, 1197, 1223, 1248, 1272, 1295, 1317, 1338, 1358, 1377, 1395, 1412, 1428, 1443, 1457, 1470, 1482, 1493, 1503, 1512, 1520, 1527, 1533, 1538, 1542, 1545]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524]
private theorem hMF_o8 : cFastB 77 76 35 320 76 77 = 1547 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1547 = 39 := by decide +kernel
private theorem hML_o8 : buildCMid 77 76 35 320 (nmin (243 + 1) 76) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 11 1547 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 243 77 76 35 = (317947, 44545102, 15799343) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 179 77 76 35 80 164 0 = 969450 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 179 77 76 35 80 84 969450 = 8057366 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 179 77 76 35 80 4 8057366 = 16584682 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 179 77 76 35 4 0 16584682 = 16588217 := by decide +kernel
private theorem hTR_o8 : triRankFastB 179 243 77 76 35 = 16588217 := by
  apply triRankFastB_of_chunk
  rw [show 243 + 1 = 80 + 164 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 164 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 243 77 76 35 320 11 39 cML_o8 rIL_o8 1547 40 357 0 0 = (1276051, 19145593) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 243 77 76 35 320 11 39 cML_o8 rIL_o8 1547 40 317 1276051 19145593 = (8811149, 162998135) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 243 77 76 35 320 11 39 cML_o8 rIL_o8 1547 40 277 8811149 162998135 = (19177292, 552945134) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 243 77 76 35 320 11 39 cML_o8 rIL_o8 1547 40 237 19177292 552945134 = (27183337, 1155026791) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 243 77 76 35 320 11 39 cML_o8 rIL_o8 1547 40 197 27183337 1155026791 = (32714237, 1789867031) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 243 77 76 35 320 11 39 cML_o8 rIL_o8 1547 40 157 32714237 1789867031 = (35770193, 2259500455) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 243 77 76 35 320 11 39 cML_o8 rIL_o8 1547 40 117 35770193 2259500455 = (36608398, 2418919163) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 243 77 76 35 320 11 39 cML_o8 rIL_o8 1547 40 77 36608398 2418919163 = (36621623, 2421901160) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 243 77 76 35 320 11 39 cML_o8 rIL_o8 1547 40 37 36621623 2421901160 = (36621623, 2421901160) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 243 77 76 35 320 11 39 cML_o8 rIL_o8 1547 37 0 36621623 2421901160 = (36621623, 2421901160) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 243 77 76 35 320 11 = (36621623, 2421901160) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 77 + 320 = 40 + 357 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 357 = 40 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 317 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win3.lo win3.hi 1 (win3.ones 8) = true := by
  change rowCheck 2101 2400 1 ⟨179, 243, 77, 76, 35, 11, 35966⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win3.h0: S=45, D=61, w=19, t=19, u=8, g=1, A=76
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem hMF_h0 : cFastB 19 19 8 80 19 19 = 108 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem hML_h0 : buildCMid 19 19 8 80 (nmin (61 + 1) 19) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 108 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 61 19 19 8 = (5670, 198864, 68238) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 45 19 19 8 62 0 0 = 75884 := by decide +kernel
private theorem hTR_h0 : triRankFastB 45 61 19 19 8 = 75884 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 61 19 19 8 80 1 10 cML_h0 rIL_h0 108 40 59 0 0 = (130389, 1124860) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 61 19 19 8 80 1 10 cML_h0 rIL_h0 108 40 19 130389 1124860 = (184734, 2859726) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 61 19 19 8 80 1 10 cML_h0 rIL_h0 108 19 0 184734 2859726 = (184734, 2859726) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 61 19 19 8 80 1 = (184734, 2859726) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 19 + 80 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win3.lo win3.hi 2 (win3.h0) = true := by
  change rowCheck 2101 2400 2 ⟨45, 61, 19, 19, 8, 1, 76⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win3.h1: S=106, D=144, w=46, t=45, u=20, g=12, A=129
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550]
private theorem hMF_h1 : cFastB 46 45 20 190 45 46 = 566 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 566 = 23 := by decide +kernel
private theorem hML_h1 : buildCMid 46 45 20 190 (nmin (144 + 1) 45) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 566 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 144 46 45 20 = (69075, 5739030, 2035120) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 106 46 45 20 80 65 0 = 622437 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 106 46 45 20 65 0 622437 = 2137458 := by decide +kernel
private theorem hTR_h1 : triRankFastB 106 144 46 45 20 = 2137458 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 144 46 45 20 190 12 23 cML_h1 rIL_h1 566 40 196 0 0 = (681051, 10917744) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 144 46 45 20 190 12 23 cML_h1 rIL_h1 566 40 156 681051 10917744 = (2698555, 72238715) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 144 46 45 20 190 12 23 cML_h1 rIL_h1 566 40 116 2698555 72238715 = (3869155, 151974855) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 144 46 45 20 190 12 23 cML_h1 rIL_h1 566 40 76 3869155 151974855 = (4170191, 183017460) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 144 46 45 20 190 12 23 cML_h1 rIL_h1 566 40 36 4170191 183017460 = (4170398, 183046191) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 144 46 45 20 190 12 23 cML_h1 rIL_h1 566 36 0 4170398 183046191 = (4170398, 183046191) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 144 46 45 20 190 12 = (4170398, 183046191) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 46 + 190 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win3.lo win3.hi 2 (win3.h1) = true := by
  change rowCheck 2101 2400 2 ⟨106, 144, 46, 45, 20, 12, 129⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win3_ok : windowCheck win3 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
