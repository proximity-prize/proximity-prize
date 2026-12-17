import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win2.o0: S=88, D=120, w=37, t=36, u=16, g=0, A=16477
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 254, 269, 283, 296, 308, 319, 329, 338, 346, 353, 359, 364, 368, 371]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361]
private theorem hMF_o0 : cFastB 37 36 16 157 36 37 = 373 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 373 = 19 := by decide +kernel
private theorem hML_o0 : buildCMid 37 36 16 157 (nmin (120 + 1) 36) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 373 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 120 37 36 16 = (38251, 2636090, 905100) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 88 37 36 16 80 41 0 = 479436 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 88 37 36 16 41 0 479436 = 985634 := by decide +kernel
private theorem hTR_o0 : triRankFastB 88 120 37 36 16 = 985634 := by
  apply triRankFastB_of_chunk
  rw [show 120 + 1 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 120 37 36 16 157 0 19 cML_o0 rIL_o0 373 40 154 0 0 = (601301, 2460233) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 120 37 36 16 157 0 19 cML_o0 rIL_o0 373 40 114 601301 2460233 = (1837704, 25437492) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 120 37 36 16 157 0 19 cML_o0 rIL_o0 373 40 74 1837704 25437492 = (2505604, 61897652) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 120 37 36 16 157 0 19 cML_o0 rIL_o0 373 40 34 2505604 61897652 = (2635393, 73228173) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 120 37 36 16 157 0 19 cML_o0 rIL_o0 373 34 0 2635393 73228173 = (2635393, 73228173) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 120 37 36 16 157 0 = (2635393, 73228173) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 37 + 157 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  exact hPK_o0_4
private theorem row_o0_ok : rowCheck win2.lo win2.hi 1 (win2.ones 0) = true := by
  change rowCheck 2501 2800 1 ⟨88, 120, 37, 36, 16, 0, 16477⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win2.o1: S=97, D=132, w=41, t=40, u=18, g=1, A=60031
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 303, 320, 336, 351, 365, 378, 390, 401, 411, 420, 428, 435, 441, 446, 450, 453]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438]
private theorem hMF_o1 : cFastB 41 40 18 173 40 41 = 455 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 455 = 21 := by decide +kernel
private theorem hML_o1 : buildCMid 41 40 18 173 (nmin (132 + 1) 40) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 455 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 132 41 40 18 = (51208, 3885902, 1345798) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 97 41 40 18 80 53 0 = 537561 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 97 41 40 18 53 0 537561 = 1455035 := by decide +kernel
private theorem hTR_o1 : triRankFastB 97 132 41 40 18 = 1455035 := by
  apply triRankFastB_of_chunk
  rw [show 132 + 1 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 132 41 40 18 173 1 21 cML_o1 rIL_o1 455 40 174 0 0 = (674760, 3396537) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 132 41 40 18 173 1 21 cML_o1 rIL_o1 455 40 134 674760 3396537 = (2383956, 33722708) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 132 41 40 18 173 1 21 cML_o1 rIL_o1 455 40 94 2383956 33722708 = (3416216, 88735808) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 132 41 40 18 173 1 21 cML_o1 rIL_o1 455 40 54 3416216 88735808 = (3740930, 117568595) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 132 41 40 18 173 1 21 cML_o1 rIL_o1 455 40 14 3740930 117568595 = (3745130, 118070608) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 132 41 40 18 173 1 21 cML_o1 rIL_o1 455 14 0 3745130 118070608 = (3745130, 118070608) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 132 41 40 18 173 1 = (3745130, 118070608) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 41 + 173 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win2.lo win2.hi 1 (win2.ones 1) = true := by
  change rowCheck 2501 2800 1 ⟨97, 132, 41, 40, 18, 1, 60031⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win2.o2: S=105, D=143, w=45, t=44, u=20, g=2, A=369641
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543]
private theorem hMF_o2 : cFastB 45 44 20 188 44 45 = 545 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 545 = 23 := by decide +kernel
private theorem hML_o2 : buildCMid 45 44 20 188 (nmin (143 + 1) 44) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 545 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 143 45 44 20 = (66240, 5454880, 1913720) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 105 45 44 20 80 64 0 = 593978 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 105 45 44 20 64 0 593978 = 2028908 := by decide +kernel
private theorem hTR_o2 : triRankFastB 105 143 45 44 20 = 2028908 := by
  apply triRankFastB_of_chunk
  rw [show 143 + 1 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 143 45 44 20 188 2 23 cML_o2 rIL_o2 545 40 193 0 0 = (734601, 4427085) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 143 45 44 20 188 2 23 cML_o2 rIL_o2 545 40 153 734601 4427085 = (2970450, 42630482) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 143 45 44 20 188 2 23 cML_o2 rIL_o2 545 40 113 2970450 42630482 = (4449375, 118921975) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 143 45 44 20 188 2 23 cML_o2 rIL_o2 545 40 73 4449375 118921975 = (5061400, 173233952) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 143 45 44 20 188 2 23 cML_o2 rIL_o2 545 40 33 5061400 173233952 = (5103664, 178284653) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 143 45 44 20 188 2 23 cML_o2 rIL_o2 545 33 0 5103664 178284653 = (5103664, 178284653) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 143 45 44 20 188 2 = (5103664, 178284653) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 45 + 188 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  exact hPK_o2_5
private theorem row_o2_ok : rowCheck win2.lo win2.hi 1 (win2.ones 2) = true := by
  change rowCheck 2501 2800 1 ⟨105, 143, 45, 44, 20, 2, 369641⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win2.o3: S=115, D=157, w=49, t=47, u=22, g=3, A=101469
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 413, 434, 454, 473, 491, 508, 524, 539, 553, 566, 578, 589, 599, 608, 616, 623, 629, 634, 638]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632]
private theorem hMF_o3 : cFastB 49 47 22 206 47 49 = 641 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 641 = 25 := by decide +kernel
private theorem hML_o3 : buildCMid 49 47 22 206 (nmin (157 + 1) 47) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 641 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 157 49 47 22 = (85645, 7733185, 2695505) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 115 49 47 22 80 78 0 = 622400 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 115 49 47 22 78 0 622400 = 2867035 := by decide +kernel
private theorem hTR_o3 : triRankFastB 115 157 49 47 22 = 2867035 := by
  apply triRankFastB_of_chunk
  rw [show 157 + 1 = 80 + 78 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  exact hTR_o3_1
private theorem hPK_o3_0 : pluckerChunk 157 49 47 22 206 3 25 cML_o3 rIL_o3 641 40 215 0 0 = (811951, 5701043) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 157 49 47 22 206 3 25 cML_o3 rIL_o3 641 40 175 811951 5701043 = (3694002, 53822898) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 157 49 47 22 206 3 25 cML_o3 rIL_o3 641 40 135 3694002 53822898 = (5797157, 158653936) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 157 49 47 22 206 3 25 cML_o3 rIL_o3 641 40 95 5797157 158653936 = (6875057, 253690256) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 157 49 47 22 206 3 25 cML_o3 rIL_o3 641 40 55 6875057 253690256 = (7071270, 277478649) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 157 49 47 22 206 3 25 cML_o3 rIL_o3 641 40 15 7071270 277478649 = (7071270, 277478649) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 157 49 47 22 206 3 25 cML_o3 rIL_o3 641 15 0 7071270 277478649 = (7071270, 277478649) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 157 49 47 22 206 3 = (7071270, 277478649) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 49 + 206 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6
private theorem row_o3_ok : rowCheck win2.lo win2.hi 1 (win2.ones 3) = true := by
  change rowCheck 2501 2800 1 ⟨115, 157, 49, 47, 22, 3, 101469⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win2.o4: S=124, D=168, w=53, t=51, u=23, g=4, A=106657
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 491, 513, 534, 554, 573, 591, 608, 624, 639, 653, 666, 678, 689, 699, 708, 716, 723, 729, 734, 738]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726]
private theorem hMF_o4 : cFastB 53 51 23 221 51 53 = 741 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 741 = 27 := by decide +kernel
private theorem hML_o4 : buildCMid 53 51 23 221 (nmin (168 + 1) 51) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 741 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 168 53 51 23 = (105670, 10224302, 3587407) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 124 53 51 23 80 89 0 = 696605 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 124 53 51 23 80 9 696605 = 3824647 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 124 53 51 23 9 0 3824647 = 3844117 := by decide +kernel
private theorem hTR_o4 : triRankFastB 124 168 53 51 23 = 3844117 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 168 53 51 23 221 4 27 cML_o4 rIL_o4 741 40 234 0 0 = (871451, 6987384) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 168 53 51 23 221 4 27 cML_o4 rIL_o4 741 40 194 871451 6987384 = (4358430, 64571245) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 168 53 51 23 221 4 27 cML_o4 rIL_o4 741 40 154 4358430 64571245 = (7120251, 196966012) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 168 53 51 23 221 4 27 cML_o4 rIL_o4 741 40 114 7120251 196966012 = (8697951, 333793872) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 168 53 51 23 221 4 27 cML_o4 rIL_o4 741 40 74 8697951 333793872 = (9154107, 389526772) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 168 53 51 23 221 4 27 cML_o4 rIL_o4 741 40 34 9154107 389526772 = (9159257, 390323334) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 168 53 51 23 221 4 27 cML_o4 rIL_o4 741 34 0 9159257 390323334 = (9159257, 390323334) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 168 53 51 23 221 4 = (9159257, 390323334) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 53 + 221 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  exact hPK_o4_6
private theorem row_o4_ok : rowCheck win2.lo win2.hi 1 (win2.ones 4) = true := by
  change rowCheck 2501 2800 1 ⟨124, 168, 53, 51, 23, 4, 106657⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win2.o5: S=131, D=178, w=56, t=55, u=24, g=5, A=141879
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 549, 572, 594, 615, 635, 654, 672, 689, 705, 720, 734, 747, 759, 770, 780, 789, 797, 804, 810, 815, 819, 822]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796]
private theorem hMF_o5 : cFastB 56 55 24 234 55 56 = 824 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 824 = 28 := by decide +kernel
private theorem hML_o5 : buildCMid 56 55 24 234 (nmin (178 + 1) 55) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 824 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 178 56 55 24 = (124452, 12757984, 4465812) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 131 56 55 24 80 99 0 = 716986 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 131 56 55 24 80 19 716986 = 4606153 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 131 56 55 24 19 0 4606153 = 4762428 := by decide +kernel
private theorem hTR_o5 : triRankFastB 131 178 56 55 24 = 4762428 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 178 56 55 24 234 5 28 cML_o5 rIL_o5 824 40 250 0 0 = (925001, 8339336) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 178 56 55 24 234 5 28 cML_o5 rIL_o5 824 40 210 925001 8339336 = (4937348, 75534748) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 178 56 55 24 234 5 28 cML_o5 rIL_o5 824 40 170 4937348 75534748 = (8327279, 234498555) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 178 56 55 24 234 5 28 cML_o5 rIL_o5 824 40 130 8327279 234498555 = (10402359, 412726235) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 178 56 55 24 234 5 28 cML_o5 rIL_o5 824 40 90 10402359 412726235 = (11183399, 508610416) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 178 56 55 24 234 5 28 cML_o5 rIL_o5 824 40 50 11183399 508610416 = (11224549, 514972740) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 178 56 55 24 234 5 28 cML_o5 rIL_o5 824 40 10 11224549 514972740 = (11224549, 514972740) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 178 56 55 24 234 5 28 cML_o5 rIL_o5 824 10 0 11224549 514972740 = (11224549, 514972740) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 178 56 55 24 234 5 = (11224549, 514972740) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 56 + 234 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win2.lo win2.hi 1 (win2.ones 5) = true := by
  change rowCheck 2501 2800 1 ⟨131, 178, 56, 55, 24, 5, 141879⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win2.o6: S=137, D=186, w=59, t=58, u=27, g=6, A=64799
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898]
private theorem hMF_o6 : cFastB 59 58 27 245 58 59 = 923 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 923 = 30 := by decide +kernel
private theorem hML_o6 : buildCMid 59 58 27 245 (nmin (186 + 1) 58) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 923 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 186 59 58 27 = (145402, 15593144, 5530666) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 137 59 58 27 80 107 0 = 773702 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 137 59 58 27 80 27 773702 = 5384701 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 137 59 58 27 27 0 5384701 = 5814046 := by decide +kernel
private theorem hTR_o6 : triRankFastB 137 186 59 58 27 = 5814046 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 186 59 58 27 245 6 30 cML_o6 rIL_o6 923 40 264 0 0 = (966651, 9679710) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 186 59 58 27 245 6 30 cML_o6 rIL_o6 923 40 224 966651 9679710 = (5502258, 86327166) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 186 59 58 27 245 6 30 cML_o6 rIL_o6 923 40 184 5502258 86327166 = (9592911, 272754376) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 186 59 58 27 245 6 30 cML_o6 rIL_o6 923 40 144 9592911 272754376 = (12214011, 494520996) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 186 59 58 27 245 6 30 cML_o6 rIL_o6 923 40 104 12214011 494520996 = (13366946, 635502292) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 186 59 58 27 245 6 30 cML_o6 rIL_o6 923 40 64 13366946 635502292 = (13489016, 654395357) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 186 59 58 27 245 6 30 cML_o6 rIL_o6 923 40 24 13489016 654395357 = (13489016, 654395357) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 186 59 58 27 245 6 30 cML_o6 rIL_o6 923 24 0 13489016 654395357 = (13489016, 654395357) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 186 59 58 27 245 6 = (13489016, 654395357) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 59 + 245 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win2.lo win2.hi 1 (win2.ones 6) = true := by
  change rowCheck 2501 2800 1 ⟨137, 186, 59, 58, 27, 6, 64799⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win2.o7: S=145, D=197, w=63, t=63, u=27, g=7, A=112876
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 685, 711, 736, 760, 783, 805, 826, 846, 865, 883, 900, 916, 931, 945, 958, 970, 981, 991, 1000, 1008, 1015, 1021, 1026, 1030, 1033, 1035]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005]
private theorem hMF_o7 : cFastB 63 63 27 260 63 63 = 1036 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1036 = 32 := by decide +kernel
private theorem hML_o7 : buildCMid 63 63 27 260 (nmin (197 + 1) 63) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1036 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 197 63 63 27 = (172494, 19614588, 6968136) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 145 63 63 27 80 118 0 = 819472 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 145 63 63 27 80 38 819472 = 6145706 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 145 63 63 27 38 0 6145706 = 7279773 := by decide +kernel
private theorem hTR_o7 : triRankFastB 145 197 63 63 27 = 7279773 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 197 63 63 27 260 7 32 cML_o7 rIL_o7 1036 40 283 0 0 = (1026151, 11299251) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 197 63 63 27 260 7 32 cML_o7 rIL_o7 1036 40 243 1026151 11299251 = (6187381, 99527744) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 197 63 63 27 260 7 32 cML_o7 rIL_o7 1036 40 203 6187381 99527744 = (11236292, 320216438) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 197 63 63 27 260 7 32 cML_o7 rIL_o7 1036 40 163 11236292 320216438 = (14644012, 601904038) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 197 63 63 27 260 7 32 cML_o7 rIL_o7 1036 40 123 14644012 601904038 = (16394756, 814003902) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 197 63 63 27 260 7 32 cML_o7 rIL_o7 1036 40 83 16394756 814003902 = (16741526, 867975193) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 197 63 63 27 260 7 32 cML_o7 rIL_o7 1036 40 43 16741526 867975193 = (16741557, 867981211) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 197 63 63 27 260 7 32 cML_o7 rIL_o7 1036 40 3 16741557 867981211 = (16741557, 867981211) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 197 63 63 27 260 7 32 cML_o7 rIL_o7 1036 3 0 16741557 867981211 = (16741557, 867981211) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 197 63 63 27 260 7 = (16741557, 867981211) := by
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
private theorem row_o7_ok : rowCheck win2.lo win2.hi 1 (win2.ones 7) = true := by
  change rowCheck 2501 2800 1 ⟨145, 197, 63, 63, 27, 7, 112876⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win2.o8: S=152, D=206, w=66, t=65, u=30, g=8, A=31300
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 712, 741, 769, 796, 822, 847, 871, 894, 916, 937, 957, 976, 994, 1011, 1027, 1042, 1056, 1069, 1081, 1092, 1102, 1111, 1119, 1126, 1132, 1137, 1141, 1144]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117]
private theorem hMF_o8 : cFastB 66 65 30 272 65 66 = 1146 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1146 = 33 := by decide +kernel
private theorem hML_o8 : buildCMid 66 65 30 272 (nmin (206 + 1) 65) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1146 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 206 66 65 30 = (199437, 23719136, 8484880) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 152 66 65 30 80 127 0 = 877631 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 152 66 65 30 80 47 877631 = 6795775 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 152 66 65 30 47 0 6795775 = 8847224 := by decide +kernel
private theorem hTR_o8 : triRankFastB 152 206 66 65 30 = 8847224 := by
  apply triRankFastB_of_chunk
  rw [show 206 + 1 = 80 + 127 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 127 = 80 + 47 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 206 66 65 30 272 8 33 cML_o8 rIL_o8 1146 40 298 0 0 = (1073751, 12895314) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 206 66 65 30 272 8 33 cML_o8 rIL_o8 1146 40 258 1073751 12895314 = (6780303, 112361755) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 206 66 65 30 272 8 33 cML_o8 rIL_o8 1146 40 218 6780303 112361755 = (12774347, 366702065) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 206 66 65 30 272 8 33 cML_o8 rIL_o8 1146 40 178 12774347 366702065 = (16961267, 706896405) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 206 66 65 30 272 8 33 cML_o8 rIL_o8 1146 40 138 16961267 706896405 = (19314588, 989601288) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 206 66 65 30 272 8 33 cML_o8 rIL_o8 1146 40 98 19314588 989601288 = (19976428, 1092926313) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 206 66 65 30 272 8 33 cML_o8 rIL_o8 1146 40 58 19976428 1092926313 = (19985747, 1094698436) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 206 66 65 30 272 8 33 cML_o8 rIL_o8 1146 40 18 19985747 1094698436 = (19985747, 1094698436) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 206 66 65 30 272 8 33 cML_o8 rIL_o8 1146 18 0 19985747 1094698436 = (19985747, 1094698436) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 206 66 65 30 272 8 = (19985747, 1094698436) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 66 + 272 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win2.lo win2.hi 1 (win2.ones 8) = true := by
  change rowCheck 2501 2800 1 ⟨152, 206, 66, 65, 30, 8, 31300⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win2.h0: S=39, D=53, w=16, t=16, u=6, g=1, A=74
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_h0 : cFastB 16 16 6 69 16 16 = 77 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 16 16 6 69 (nmin (53 + 1) 16) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 77 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 53 16 16 6 = (3542, 107492, 35308) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 39 16 16 6 54 0 0 = 41306 := by decide +kernel
private theorem hTR_h0 : triRankFastB 39 53 16 16 6 = 41306 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 53 16 16 6 69 1 8 cML_h0 rIL_h0 77 40 45 0 0 = (80795, 784319) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 53 16 16 6 69 1 8 cML_h0 rIL_h0 77 40 5 80795 784319 = (98848, 1365534) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 53 16 16 6 69 1 8 cML_h0 rIL_h0 77 5 0 98848 1365534 = (98848, 1365534) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 53 16 16 6 69 1 = (98848, 1365534) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 16 + 69 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win2.lo win2.hi 2 (win2.h0) = true := by
  change rowCheck 2501 2800 2 ⟨39, 53, 16, 16, 6, 1, 74⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win2.h1: S=109, D=148, w=47, t=46, u=20, g=15, A=143
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570]
private theorem hMF_h1 : cFastB 47 46 20 195 46 47 = 587 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 587 = 24 := by decide +kernel
private theorem hML_h1 : buildCMid 47 46 20 195 (nmin (148 + 1) 46) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 587 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 148 47 46 20 = (73692, 6287927, 2214108) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 109 47 46 20 80 69 0 = 627397 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 109 47 46 20 69 0 627397 = 2348484 := by decide +kernel
private theorem hTR_h1 : triRankFastB 109 148 47 46 20 = 2348484 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 148 47 46 20 195 15 24 cML_h1 rIL_h1 587 40 202 0 0 = (687001, 13073786) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 148 47 46 20 195 15 24 cML_h1 rIL_h1 587 40 162 687001 13073786 = (2783771, 82879414) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 148 47 46 20 195 15 24 cML_h1 rIL_h1 587 40 122 2783771 82879414 = (4013351, 170279714) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 148 47 46 20 195 15 24 cML_h1 rIL_h1 587 40 82 4013351 170279714 = (4336231, 204607839) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 148 47 46 20 195 15 24 cML_h1 rIL_h1 587 40 42 4336231 204607839 = (4336453, 204639505) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 148 47 46 20 195 15 24 cML_h1 rIL_h1 587 40 2 4336453 204639505 = (4336453, 204639505) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 148 47 46 20 195 15 24 cML_h1 rIL_h1 587 2 0 4336453 204639505 = (4336453, 204639505) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 148 47 46 20 195 15 = (4336453, 204639505) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 47 + 195 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win2.lo win2.hi 2 (win2.h1) = true := by
  change rowCheck 2501 2800 2 ⟨109, 148, 47, 46, 20, 15, 143⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win2_ok : windowCheck win2 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
