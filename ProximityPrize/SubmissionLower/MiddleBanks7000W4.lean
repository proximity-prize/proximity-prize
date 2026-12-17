import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win4.o0: S=88, D=120, w=37, t=36, u=16, g=0, A=18907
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
private theorem row_o0_ok : rowCheck win4.lo win4.hi 1 (win4.ones 0) = true := by
  change rowCheck 3001 3150 1 ⟨88, 120, 37, 36, 16, 0, 18907⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win4.o1: S=99, D=134, w=42, t=41, u=18, g=1, A=77449
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 322, 339, 355, 370, 384, 397, 409, 420, 430, 439, 447, 454, 460, 465, 469, 472]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459]
private theorem hMF_o1 : cFastB 42 41 18 176 41 42 = 474 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 474 = 21 := by decide +kernel
private theorem hML_o1 : buildCMid 42 41 18 176 (nmin (134 + 1) 41) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 474 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 134 42 41 18 = (54057, 4168966, 1451684) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 99 42 41 18 80 55 0 = 564302 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 99 42 41 18 55 0 564302 = 1576339 := by decide +kernel
private theorem hTR_o1 : triRankFastB 99 134 42 41 18 = 1576339 := by
  apply triRankFastB_of_chunk
  rw [show 134 + 1 = 80 + 55 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 134 42 41 18 176 1 21 cML_o1 rIL_o1 474 40 178 0 0 = (686654, 3455715) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 134 42 41 18 176 1 21 cML_o1 rIL_o1 474 40 138 686654 3455715 = (2504931, 34686552) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 134 42 41 18 176 1 21 cML_o1 rIL_o1 474 40 98 2504931 34686552 = (3629291, 93511052) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 134 42 41 18 176 1 21 cML_o1 rIL_o1 474 40 58 3629291 93511052 = (4010916, 127204344) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 134 42 41 18 176 1 21 cML_o1 rIL_o1 474 40 18 4010916 127204344 = (4019505, 128224583) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 134 42 41 18 176 1 21 cML_o1 rIL_o1 474 18 0 4019505 128224583 = (4019505, 128224583) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 134 42 41 18 176 1 = (4019505, 128224583) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 42 + 176 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win4.lo win4.hi 1 (win4.ones 1) = true := by
  change rowCheck 3001 3150 1 ⟨99, 134, 42, 41, 18, 1, 77449⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win4.o2: S=109, D=148, w=47, t=47, u=20, g=2, A=9426
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567]
private theorem hMF_o2 : cFastB 47 47 20 195 47 47 = 588 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 588 = 24 := by decide +kernel
private theorem hML_o2 : buildCMid 47 47 20 195 (nmin (148 + 1) 47) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 588 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 148 47 47 20 = (73794, 6297872, 2218902) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 109 47 47 20 80 69 0 = 628793 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 109 47 47 20 69 0 628793 = 2351013 := by decide +kernel
private theorem hTR_o2 : triRankFastB 109 148 47 47 20 = 2351013 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 148 47 47 20 195 2 24 cML_o2 rIL_o2 588 40 202 0 0 = (764351, 4604780) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 148 47 47 20 195 2 24 cML_o2 rIL_o2 588 40 162 764351 4604780 = (3268501, 45090787) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 148 47 47 20 195 2 24 cML_o2 rIL_o2 588 40 122 3268501 45090787 = (5009318, 131356764) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 148 47 47 20 195 2 24 cML_o2 rIL_o2 588 40 82 5009318 131356764 = (5811204, 201373438) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 148 47 47 20 195 2 24 cML_o2 rIL_o2 588 40 42 5811204 201373438 = (5903114, 212305802) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 148 47 47 20 195 2 24 cML_o2 rIL_o2 588 40 2 5903114 212305802 = (5903114, 212305802) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 148 47 47 20 195 2 24 cML_o2 rIL_o2 588 2 0 5903114 212305802 = (5903114, 212305802) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 148 47 47 20 195 2 = (5903114, 212305802) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 47 + 195 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win4.lo win4.hi 1 (win4.ones 2) = true := by
  change rowCheck 3001 3150 1 ⟨109, 148, 47, 47, 20, 2, 9426⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win4.o3: S=119, D=162, w=51, t=49, u=22, g=3, A=52202
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 459, 480, 500, 519, 537, 554, 570, 585, 599, 612, 624, 635, 645, 654, 662, 669, 675, 680, 684]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684]
private theorem hMF_o3 : cFastB 51 49 22 213 49 51 = 687 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 687 = 26 := by decide +kernel
private theorem hML_o3 : buildCMid 51 49 22 213 (nmin (162 + 1) 49) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 687 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 162 51 49 22 = (94537, 8817621, 3085460) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 119 51 49 22 80 83 0 = 655997 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 119 51 49 22 80 3 655997 = 3280469 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 119 51 49 22 3 0 3280469 = 3281644 := by decide +kernel
private theorem hTR_o3 : triRankFastB 119 162 51 49 22 = 3281644 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 162 51 49 22 213 3 26 cML_o3 rIL_o3 687 40 224 0 0 = (841701, 5908488) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 162 51 49 22 213 3 26 cML_o3 rIL_o3 687 40 184 841701 5908488 = (4014837, 56460343) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 162 51 49 22 213 3 26 cML_o3 rIL_o3 687 40 144 4014837 56460343 = (6437239, 172368848) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 162 51 49 22 213 3 26 cML_o3 rIL_o3 687 40 104 6437239 172368848 = (7761379, 286836008) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 162 51 49 22 213 3 26 cML_o3 rIL_o3 687 40 64 7761379 286836008 = (8080678, 325438426) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 162 51 49 22 213 3 26 cML_o3 rIL_o3 687 40 24 8080678 325438426 = (8081239, 325525352) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 162 51 49 22 213 3 26 cML_o3 rIL_o3 687 24 0 8081239 325525352 = (8081239, 325525352) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 162 51 49 22 213 3 = (8081239, 325525352) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 51 + 213 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6
private theorem row_o3_ok : rowCheck win4.lo win4.hi 1 (win4.ones 3) = true := by
  change rowCheck 3001 3150 1 ⟨119, 162, 51, 49, 22, 3, 52202⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win4.o4: S=128, D=174, w=55, t=53, u=24, g=4, A=43573
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 524, 547, 569, 590, 610, 629, 647, 664, 680, 695, 709, 722, 734, 745, 755, 764, 772, 779, 785, 790, 794]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782]
private theorem hMF_o4 : cFastB 55 53 24 229 53 55 = 797 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 797 = 28 := by decide +kernel
private theorem hML_o4 : buildCMid 55 53 24 229 (nmin (174 + 1) 53) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 797 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 174 55 53 24 = (117638, 11792272, 4147911) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 128 55 53 24 80 95 0 = 710777 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 128 55 53 24 80 15 710777 = 4314895 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 128 55 53 24 15 0 4314895 = 4394795 := by decide +kernel
private theorem hTR_o4 : triRankFastB 128 174 55 53 24 = 4394795 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 174 55 53 24 229 4 28 cML_o4 rIL_o4 797 40 244 0 0 = (907151, 7272018) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 174 55 53 24 229 4 28 cML_o4 rIL_o4 797 40 204 907151 7272018 = (4754500, 68001460) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 174 55 53 24 229 4 28 cML_o4 rIL_o4 797 40 164 4754500 68001460 = (7955311, 214698703) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 174 55 53 24 229 4 28 cML_o4 rIL_o4 797 40 124 7955311 214698703 = (9884531, 378165403) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 174 55 53 24 229 4 28 cML_o4 rIL_o4 797 40 84 9884531 378165403 = (10571626, 461467930) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 174 55 53 24 229 4 28 cML_o4 rIL_o4 797 40 44 10571626 461467930 = (10599607, 465746474) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 174 55 53 24 229 4 28 cML_o4 rIL_o4 797 40 4 10599607 465746474 = (10599607, 465746474) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 174 55 53 24 229 4 28 cML_o4 rIL_o4 797 4 0 10599607 465746474 = (10599607, 465746474) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 174 55 53 24 229 4 = (10599607, 465746474) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 55 + 229 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win4.lo win4.hi 1 (win4.ones 4) = true := by
  change rowCheck 3001 3150 1 ⟨128, 174, 55, 53, 24, 4, 43573⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win4.o5: S=136, D=185, w=59, t=59, u=25, g=5, A=159861
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 610, 634, 657, 679, 700, 720, 739, 757, 774, 790, 805, 819, 832, 844, 855, 865, 874, 882, 889, 895, 900, 904, 907, 909]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885]
private theorem hMF_o5 : cFastB 59 59 25 244 59 59 = 910 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 910 = 30 := by decide +kernel
private theorem hML_o5 : buildCMid 59 59 25 244 (nmin (185 + 1) 59) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 910 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 185 59 59 25 = (142415, 15202005, 5379660) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 136 59 59 25 80 106 0 = 763352 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 136 59 59 25 80 26 763352 = 5249208 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 136 59 59 25 26 0 5249208 = 5633319 := by decide +kernel
private theorem hTR_o5 : triRankFastB 136 185 59 59 25 = 5633319 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 185 59 59 25 244 5 30 cML_o5 rIL_o5 910 40 263 0 0 = (966651, 8713059) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 185 59 59 25 244 5 30 cML_o5 rIL_o5 910 40 223 966651 8713059 = (5459737, 79887320) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 185 59 59 25 244 5 30 cML_o5 rIL_o5 910 40 183 5459737 79887320 = (9518977, 257859890) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 185 59 59 25 244 5 30 cML_o5 rIL_o5 910 40 143 9518977 257859890 = (12132377, 474178990) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 185 59 59 25 244 5 30 cML_o5 rIL_o5 910 40 103 12132377 474178990 = (13297957, 614630717) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 185 59 59 25 244 5 30 cML_o5 rIL_o5 910 40 63 13297957 614630717 = (13429767, 634810568) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 185 59 59 25 244 5 30 cML_o5 rIL_o5 910 40 23 13429767 634810568 = (13429767, 634810568) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 185 59 59 25 244 5 30 cML_o5 rIL_o5 910 23 0 13429767 634810568 = (13429767, 634810568) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 185 59 59 25 244 5 = (13429767, 634810568) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 59 + 244 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win4.lo win4.hi 1 (win4.ones 5) = true := by
  change rowCheck 3001 3150 1 ⟨136, 185, 59, 59, 25, 5, 159861⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win4.o6: S=146, D=199, w=62, t=61, u=27, g=6, A=67086
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 657, 683, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993]
private theorem hMF_o6 : cFastB 62 61 27 261 61 62 = 1007 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1007 = 31 := by decide +kernel
private theorem hML_o6 : buildCMid 62 61 27 261 (nmin (199 + 1) 61) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1007 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 199 62 61 27 = (170214, 19485195, 6780030) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 146 62 61 27 80 120 0 = 754558 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 146 62 61 27 80 40 754558 = 5937220 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 146 62 61 27 40 0 5937220 = 7235406 := by decide +kernel
private theorem hTR_o6 : triRankFastB 146 199 62 61 27 = 7235406 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 199 62 61 27 261 6 31 cML_o6 rIL_o6 1007 40 283 0 0 = (1044001, 10451117) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 199 62 61 27 261 6 31 cML_o6 rIL_o6 1007 40 243 1044001 10451117 = (6237759, 94451862) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 199 62 61 27 261 6 31 cML_o6 rIL_o6 1007 40 203 6237759 94451862 = (11283055, 310458213) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 199 62 61 27 261 6 31 cML_o6 rIL_o6 1007 40 163 11283055 310458213 = (14734035, 592592233) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 199 62 61 27 261 6 31 cML_o6 rIL_o6 1007 40 123 14734035 592592233 = (16573965, 814035667) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 199 62 61 27 261 6 31 cML_o6 rIL_o6 1007 40 83 16573965 814035667 = (16995445, 879472671) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 199 62 61 27 261 6 31 cML_o6 rIL_o6 1007 40 43 16995445 879472671 = (16996291, 879634197) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 199 62 61 27 261 6 31 cML_o6 rIL_o6 1007 40 3 16996291 879634197 = (16996291, 879634197) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 199 62 61 27 261 6 31 cML_o6 rIL_o6 1007 3 0 16996291 879634197 = (16996291, 879634197) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 199 62 61 27 261 6 = (16996291, 879634197) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 62 + 261 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win4.lo win4.hi 1 (win4.ones 6) = true := by
  change rowCheck 3001 3150 1 ⟨146, 199, 62, 61, 27, 6, 67086⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win4.o7: S=158, D=215, w=67, t=63, u=30, g=7, A=431417
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 743, 772, 800, 827, 853, 878, 902, 925, 947, 968, 988, 1007, 1025, 1042, 1058, 1073, 1087, 1100, 1112, 1123, 1133, 1142, 1150, 1157, 1163]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141]
private theorem hMF_o7 : cFastB 67 63 30 282 63 67 = 1168 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1168 = 34 := by decide +kernel
private theorem hML_o7 : buildCMid 67 63 30 282 (nmin (215 + 1) 63) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1168 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 215 67 63 30 = (213475, 26382544, 9186023) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 158 67 63 30 80 136 0 = 804103 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 158 67 63 30 80 56 804103 = 6688105 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 158 67 63 30 56 0 6688105 = 9849453 := by decide +kernel
private theorem hTR_o7 : triRankFastB 158 215 67 63 30 = 9849453 := by
  apply triRankFastB_of_chunk
  rw [show 215 + 1 = 80 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 136 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 215 67 63 30 282 7 34 cML_o7 rIL_o7 1168 40 309 0 0 = (1133251, 12474453) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 215 67 63 30 282 7 34 cML_o7 rIL_o7 1168 40 269 1133251 12474453 = (7247166, 111644508) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 215 67 63 30 282 7 34 cML_o7 rIL_o7 1168 40 229 7247166 111644508 = (13876317, 377522185) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 215 67 63 30 282 7 34 cML_o7 rIL_o7 1168 40 189 13876317 377522185 = (18673517, 755254125) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 215 67 63 30 282 7 34 cML_o7 rIL_o7 1168 40 149 18673517 755254125 = (21601917, 1100450065) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 215 67 63 30 282 7 34 cML_o7 rIL_o7 1168 40 109 21601917 1100450065 = (22712103, 1272472815) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 215 67 63 30 282 7 34 cML_o7 rIL_o7 1168 40 69 22712103 1272472815 = (22784609, 1286084821) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 215 67 63 30 282 7 34 cML_o7 rIL_o7 1168 40 29 22784609 1286084821 = (22784609, 1286084821) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 215 67 63 30 282 7 34 cML_o7 rIL_o7 1168 29 0 22784609 1286084821 = (22784609, 1286084821) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 215 67 63 30 282 7 = (22784609, 1286084821) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 67 + 282 = 40 + 309 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 309 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win4.lo win4.hi 1 (win4.ones 7) = true := by
  change rowCheck 3001 3150 1 ⟨158, 215, 67, 63, 30, 7, 431417⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win4.o8: S=164, D=223, w=70, t=69, u=30, g=8, A=31373
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 806, 836, 865, 893, 920, 946, 971, 995, 1018, 1040, 1061, 1081, 1100, 1118, 1135, 1151, 1166, 1180, 1193, 1205, 1216, 1226, 1235, 1243, 1250, 1256, 1261, 1265, 1268]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261]
private theorem hMF_o8 : cFastB 70 69 30 293 69 70 = 1270 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1270 = 35 := by decide +kernel
private theorem hML_o8 : buildCMid 70 69 30 293 (nmin (223 + 1) 69) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1270 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 223 70 69 30 = (240065, 30825880, 10783110) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 164 70 69 30 80 144 0 = 855286 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 164 70 69 30 80 64 855286 = 7092687 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 164 70 69 30 64 0 7092687 = 11476812 := by decide +kernel
private theorem hTR_o8 : triRankFastB 164 223 70 69 30 = 11476812 := by
  apply triRankFastB_of_chunk
  rw [show 223 + 1 = 80 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 144 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 223 70 69 30 293 8 35 cML_o8 rIL_o8 1270 40 323 0 0 = (1174901, 14106377) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 223 70 69 30 293 8 35 cML_o8 rIL_o8 1270 40 283 1174901 14106377 = (7732308, 124383094) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 223 70 69 30 293 8 35 cML_o8 rIL_o8 1270 40 243 7732308 124383094 = (15318972, 420813038) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 223 70 69 30 293 8 35 cML_o8 rIL_o8 1270 40 203 15318972 420813038 = (20932732, 854955458) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 223 70 69 30 293 8 35 cML_o8 rIL_o8 1270 40 163 20932732 854955458 = (24514492, 1272814678) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 223 70 69 30 293 8 35 cML_o8 rIL_o8 1270 40 123 24514492 1272814678 = (26085606, 1515553793) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 223 70 69 30 293 8 35 cML_o8 rIL_o8 1270 40 83 26085606 1515553793 = (26270470, 1550329427) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 223 70 69 30 293 8 35 cML_o8 rIL_o8 1270 40 43 26270470 1550329427 = (26270470, 1550329427) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 223 70 69 30 293 8 35 cML_o8 rIL_o8 1270 40 3 26270470 1550329427 = (26270470, 1550329427) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 223 70 69 30 293 8 35 cML_o8 rIL_o8 1270 3 0 26270470 1550329427 = (26270470, 1550329427) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 223 70 69 30 293 8 = (26270470, 1550329427) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 70 + 293 = 40 + 323 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 323 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win4.lo win4.hi 1 (win4.ones 8) = true := by
  change rowCheck 3001 3150 1 ⟨164, 223, 70, 69, 30, 8, 31373⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win4.h0: S=34, D=46, w=14, t=14, u=6, g=1, A=69
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_h0 : cFastB 14 14 6 60 14 14 = 63 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 14 14 6 60 (nmin (46 + 1) 14) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 63 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 46 14 14 6 = (2520, 66444, 22288) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 34 14 14 6 47 0 0 = 25801 := by decide +kernel
private theorem hTR_h0 : triRankFastB 34 46 14 14 6 = 25801 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 46 14 14 6 60 1 7 cML_h0 rIL_h0 63 40 34 0 0 = (54646, 549047) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 46 14 14 6 60 1 7 cML_h0 rIL_h0 63 34 0 54646 549047 = (60549, 735725) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 46 14 14 6 60 1 = (60549, 735725) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 14 + 60 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win4.lo win4.hi 2 (win4.h0) = true := by
  change rowCheck 3001 3150 2 ⟨34, 46, 14, 14, 6, 1, 69⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win4.h1: S=94, D=128, w=40, t=40, u=17, g=12, A=129
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416]
private theorem hMF_h1 : cFastB 40 40 17 168 40 40 = 432 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 432 = 20 := by decide +kernel
private theorem hML_h1 : buildCMid 40 40 17 168 (nmin (128 + 1) 40) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 432 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 128 40 40 17 = (47088, 3468348, 1204059) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 94 40 40 17 80 49 0 = 526272 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 94 40 40 17 49 0 526272 = 1294116 := by decide +kernel
private theorem hTR_h1 : triRankFastB 94 128 40 40 17 = 1294116 := by
  apply triRankFastB_of_chunk
  rw [show 128 + 1 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 128 40 40 17 168 12 20 cML_h1 rIL_h1 432 40 168 0 0 = (584510, 9387343) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 128 40 40 17 168 12 20 cML_h1 rIL_h1 432 40 128 584510 9387343 = (1840878, 53022670) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 128 40 40 17 168 12 20 cML_h1 rIL_h1 432 40 88 1840878 53022670 = (2407334, 94184674) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 128 40 40 17 168 12 20 cML_h1 rIL_h1 432 40 48 2407334 94184674 = (2451432, 98775233) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 128 40 40 17 168 12 20 cML_h1 rIL_h1 432 40 8 2451432 98775233 = (2451432, 98775233) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 128 40 40 17 168 12 20 cML_h1 rIL_h1 432 8 0 2451432 98775233 = (2451432, 98775233) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 128 40 40 17 168 12 = (2451432, 98775233) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 40 + 168 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win4.lo win4.hi 2 (win4.h1) = true := by
  change rowCheck 3001 3150 2 ⟨94, 128, 40, 40, 17, 12, 129⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win4_ok : windowCheck win4 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
