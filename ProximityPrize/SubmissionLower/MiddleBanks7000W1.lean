import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win1.o0: S=88, D=120, w=37, t=36, u=16, g=0, A=14468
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
private theorem row_o0_ok : rowCheck win1.lo win1.hi 1 (win1.ones 0) = true := by
  change rowCheck 2041 2500 1 ⟨88, 120, 37, 36, 16, 0, 14468⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win1.o1: S=95, D=129, w=41, t=40, u=18, g=1, A=108548
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 303, 320, 336, 351, 365, 378, 390, 401, 411, 420, 428, 435, 441, 446, 450, 453]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438]
private theorem hMF_o1 : cFastB 41 40 18 170 40 41 = 455 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 455 = 21 := by decide +kernel
private theorem hML_o1 : buildCMid 41 40 18 170 (nmin (129 + 1) 40) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 455 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 129 41 40 18 = (49843, 3707087, 1308985) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 95 41 40 18 80 50 0 = 558011 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 95 41 40 18 50 0 558011 = 1385809 := by decide +kernel
private theorem hTR_o1 : triRankFastB 95 129 41 40 18 = 1385809 := by
  apply triRankFastB_of_chunk
  rw [show 129 + 1 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 129 41 40 18 170 1 21 cML_o1 rIL_o1 455 40 171 0 0 = (656919, 3307770) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 129 41 40 18 170 1 21 cML_o1 rIL_o1 455 40 131 656919 3307770 = (2311569, 32622050) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 129 41 40 18 170 1 21 cML_o1 rIL_o1 455 40 91 2311569 32622050 = (3289229, 84586970) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 129 41 40 18 170 1 21 cML_o1 rIL_o1 455 40 51 3289229 84586970 = (3568465, 109185212) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 129 41 40 18 170 1 21 cML_o1 rIL_o1 455 40 11 3568465 109185212 = (3570071, 109377134) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 129 41 40 18 170 1 21 cML_o1 rIL_o1 455 11 0 3570071 109377134 = (3570071, 109377134) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 129 41 40 18 170 1 = (3570071, 109377134) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 41 + 170 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win1.lo win1.hi 1 (win1.ones 1) = true := by
  change rowCheck 2041 2500 1 ⟨95, 129, 41, 40, 18, 1, 108548⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win1.o2: S=105, D=143, w=45, t=44, u=20, g=2, A=4176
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
private theorem row_o2_ok : rowCheck win1.lo win1.hi 1 (win1.ones 2) = true := by
  change rowCheck 2041 2500 1 ⟨105, 143, 45, 44, 20, 2, 4176⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win1.o3: S=111, D=151, w=48, t=47, u=21, g=3, A=16652
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 406, 426, 445, 463, 480, 496, 511, 525, 538, 550, 561, 571, 580, 588, 595, 601, 606, 610, 613]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607]
private theorem hMF_o3 : cFastB 48 47 21 199 47 48 = 615 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 615 = 24 := by decide +kernel
private theorem hML_o3 : buildCMid 48 47 21 199 (nmin (151 + 1) 47) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 615 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 151 48 47 21 = (78744, 6856358, 2423588) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 111 48 47 21 80 72 0 = 638922 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 111 48 47 21 72 0 638922 = 2547907 := by decide +kernel
private theorem hTR_o3 : triRankFastB 111 151 48 47 21 = 2547907 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  exact hTR_o3_1
private theorem hPK_o3_0 : pluckerChunk 151 48 47 21 199 3 24 cML_o3 rIL_o3 615 40 207 0 0 = (776251, 5452109) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 151 48 47 21 199 3 24 cML_o3 rIL_o3 615 40 167 776251 5452109 = (3415165, 50754864) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 151 48 47 21 199 3 24 cML_o3 rIL_o3 615 40 127 3415165 50754864 = (5269085, 144934576) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 151 48 47 21 199 3 24 cML_o3 rIL_o3 615 40 87 5269085 144934576 = (6140231, 222200325) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 151 48 47 21 199 3 24 cML_o3 rIL_o3 615 40 47 6140231 222200325 = (6249039, 235322958) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 151 48 47 21 199 3 24 cML_o3 rIL_o3 615 40 7 6249039 235322958 = (6249039, 235322958) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 151 48 47 21 199 3 24 cML_o3 rIL_o3 615 7 0 6249039 235322958 = (6249039, 235322958) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 151 48 47 21 199 3 = (6249039, 235322958) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 48 + 199 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6
private theorem row_o3_ok : rowCheck win1.lo win1.hi 1 (win1.ones 3) = true := by
  change rowCheck 2041 2500 1 ⟨111, 151, 48, 47, 21, 3, 16652⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win1.o4: S=119, D=162, w=51, t=49, u=23, g=4, A=25413
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672]
private theorem hMF_o4 : cFastB 51 49 23 213 49 51 = 693 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 693 = 26 := by decide +kernel
private theorem hML_o4 : buildCMid 51 49 23 213 (nmin (162 + 1) 49) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 693 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 162 51 49 23 = (95362, 8894956, 3125455) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 119 51 49 23 80 83 0 = 661702 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 119 51 49 23 80 3 661702 = 3308694 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 119 51 49 23 3 0 3308694 = 3309869 := by decide +kernel
private theorem hTR_o4 : triRankFastB 119 162 51 49 23 = 3309869 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 162 51 49 23 213 4 26 cML_o4 rIL_o4 693 40 224 0 0 = (835751, 6702750) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 162 51 49 23 213 4 26 cML_o4 rIL_o4 693 40 184 835751 6702750 = (3996311, 61187220) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 162 51 49 23 213 4 26 cML_o4 rIL_o4 693 40 144 3996311 61187220 = (6382223, 180266077) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 162 51 49 23 213 4 26 cML_o4 rIL_o4 693 40 104 6382223 180266077 = (7659804, 293285009) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 162 51 49 23 213 4 26 cML_o4 rIL_o4 693 40 64 7659804 293285009 = (7940813, 327711848) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 162 51 49 23 213 4 26 cML_o4 rIL_o4 693 40 24 7940813 327711848 = (7940902, 327725914) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 162 51 49 23 213 4 26 cML_o4 rIL_o4 693 24 0 7940902 327725914 = (7940902, 327725914) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 162 51 49 23 213 4 = (7940902, 327725914) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 51 + 213 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  exact hPK_o4_6
private theorem row_o4_ok : rowCheck win1.lo win1.hi 1 (win1.ones 4) = true := by
  change rowCheck 2041 2500 1 ⟨119, 162, 51, 49, 23, 4, 25413⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win1.o5: S=126, D=172, w=54, t=53, u=23, g=5, A=199255
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 515, 537, 558, 578, 597, 615, 632, 648, 663, 677, 690, 702, 713, 723, 732, 740, 747, 753, 758, 762, 765]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739]
private theorem hMF_o5 : cFastB 54 53 23 226 53 54 = 767 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 767 = 27 := by decide +kernel
private theorem hML_o5 : buildCMid 54 53 23 226 (nmin (172 + 1) 53) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 767 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 172 54 53 23 = (112009, 11092153, 3872430) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 126 54 53 23 80 93 0 = 676452 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 126 54 53 23 80 13 676452 = 4046552 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 126 54 53 23 13 0 4046552 = 4099787 := by decide +kernel
private theorem hTR_o5 : triRankFastB 126 172 54 53 23 = 4099787 := by
  apply triRankFastB_of_chunk
  rw [show 172 + 1 = 80 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 93 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 172 54 53 23 226 5 27 cML_o5 rIL_o5 767 40 240 0 0 = (889301, 8019002) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 172 54 53 23 226 5 27 cML_o5 rIL_o5 767 40 200 889301 8019002 = (4536565, 71763406) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 172 54 53 23 226 5 27 cML_o5 rIL_o5 767 40 160 4536565 71763406 = (7470953, 215512009) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 172 54 53 23 226 5 27 cML_o5 rIL_o5 767 40 120 7470953 215512009 = (9179573, 365690769) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 172 54 53 23 226 5 27 cML_o5 rIL_o5 767 40 80 9179573 365690769 = (9711362, 431539035) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 172 54 53 23 226 5 27 cML_o5 rIL_o5 767 40 40 9711362 431539035 = (9721134, 433064457) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 172 54 53 23 226 5 27 cML_o5 rIL_o5 767 40 0 9721134 433064457 = (9721134, 433064457) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 172 54 53 23 226 5 = (9721134, 433064457) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 54 + 226 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  exact hPK_o5_6
private theorem row_o5_ok : rowCheck win1.lo win1.hi 1 (win1.ones 5) = true := by
  change rowCheck 2041 2500 1 ⟨126, 172, 54, 53, 23, 5, 199255⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win1.o6: S=133, D=181, w=57, t=55, u=25, g=6, A=42432
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 558, 582, 605, 627, 648, 668, 687, 705, 722, 738, 753, 767, 780, 792, 803, 813, 822, 830, 837, 843, 848, 852]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837]
private theorem hMF_o6 : cFastB 57 55 25 238 55 57 = 855 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 855 = 29 := by decide +kernel
private theorem hML_o6 : buildCMid 57 55 25 238 (nmin (181 + 1) 55) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 855 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 181 57 55 25 = (131326, 13688125, 4803418) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 133 57 55 25 80 102 0 = 724192 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 133 57 55 25 80 22 724192 = 4854385 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 133 57 55 25 22 0 4854385 = 5091699 := by decide +kernel
private theorem hTR_o6 : triRankFastB 133 181 57 55 25 = 5091699 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 181 57 55 25 238 6 29 cML_o6 rIL_o6 855 40 255 0 0 = (936901, 9383015) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 181 57 55 25 238 6 29 cML_o6 rIL_o6 855 40 215 936901 9383015 = (5104697, 82848221) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 181 57 55 25 238 6 29 cML_o6 rIL_o6 855 40 175 5104697 82848221 = (8678387, 253847826) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 181 57 55 25 238 6 29 cML_o6 rIL_o6 855 40 135 8678387 253847826 = (10887247, 445832846) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 181 57 55 25 238 6 29 cML_o6 rIL_o6 855 40 95 10887247 445832846 = (11747676, 552526364) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 181 57 55 25 238 6 29 cML_o6 rIL_o6 855 40 55 11747676 552526364 = (11800520, 560769894) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 181 57 55 25 238 6 29 cML_o6 rIL_o6 855 40 15 11800520 560769894 = (11800520, 560769894) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 181 57 55 25 238 6 29 cML_o6 rIL_o6 855 15 0 11800520 560769894 = (11800520, 560769894) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 181 57 55 25 238 6 = (11800520, 560769894) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 57 + 238 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win1.lo win1.hi 1 (win1.ones 6) = true := by
  change rowCheck 2041 2500 1 ⟨133, 181, 57, 55, 25, 6, 42432⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win1.o7: S=140, D=190, w=60, t=58, u=26, g=7, A=72765
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 620, 645, 669, 692, 714, 735, 755, 774, 792, 809, 825, 840, 854, 867, 879, 890, 900, 909, 917, 924, 930, 935, 939]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940]
private theorem hMF_o7 : cFastB 60 58 26 250 58 60 = 942 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 942 = 30 := by decide +kernel
private theorem hML_o7 : buildCMid 60 58 26 250 (nmin (190 + 1) 58) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 942 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 190 60 58 26 = (151750, 16609847, 5837511) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 140 60 58 26 80 111 0 = 769307 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 140 60 58 26 80 31 769307 = 5572250 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 140 60 58 26 31 0 5572250 = 6211115 := by decide +kernel
private theorem hTR_o7 : triRankFastB 140 190 60 58 26 = 6211115 := by
  apply triRankFastB_of_chunk
  rw [show 190 + 1 = 80 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 111 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 190 60 58 26 250 7 30 cML_o7 rIL_o7 942 40 270 0 0 = (984501, 10842228) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 190 60 58 26 250 7 30 cML_o7 rIL_o7 942 40 230 984501 10842228 = (5659281, 94530614) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 190 60 58 26 250 7 30 cML_o7 rIL_o7 942 40 190 5659281 94530614 = (9926274, 294013413) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 190 60 58 26 250 7 30 cML_o7 rIL_o7 942 40 150 9926274 294013413 = (12692314, 531583213) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 190 60 58 26 250 7 30 cML_o7 rIL_o7 942 40 110 12692314 531583213 = (13956044, 688058495) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 190 60 58 26 250 7 30 cML_o7 rIL_o7 942 40 70 13956044 688058495 = (14109932, 712182291) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 190 60 58 26 250 7 30 cML_o7 rIL_o7 942 40 30 14109932 712182291 = (14109932, 712182291) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 190 60 58 26 250 7 30 cML_o7 rIL_o7 942 30 0 14109932 712182291 = (14109932, 712182291) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 190 60 58 26 250 7 = (14109932, 712182291) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 60 + 250 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  exact hPK_o7_7
private theorem row_o7_ok : rowCheck win1.lo win1.hi 1 (win1.ones 7) = true := by
  change rowCheck 2041 2500 1 ⟨140, 190, 60, 58, 26, 7, 72765⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win1.o8: S=151, D=206, w=64, t=62, u=26, g=8, A=30787
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 648, 675, 702, 728, 753, 777, 800, 822, 843, 863, 882, 900, 917, 933, 948, 962, 975, 987, 998, 1008, 1017, 1025, 1032, 1038, 1043, 1047]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048]
private theorem hMF_o8 : cFastB 64 62 26 270 62 64 = 1050 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_o8 : buildCMid 64 62 26 270 (nmin (206 + 1) 62) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1050 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 206 64 62 26 = (183844, 21772053, 7494373) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 151 64 62 26 80 127 0 = 749277 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 151 64 62 26 80 47 749277 = 6115549 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 151 64 62 26 47 0 6115549 = 8080120 := by decide +kernel
private theorem hTR_o8 : triRankFastB 151 206 64 62 26 = 8080120 := by
  apply triRankFastB_of_chunk
  rw [show 206 + 1 = 80 + 127 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 127 = 80 + 47 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 206 64 62 26 270 8 32 cML_o8 rIL_o8 1050 40 294 0 0 = (1073751, 12895314) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 206 64 62 26 270 8 32 cML_o8 rIL_o8 1050 40 254 1073751 12895314 = (6525662, 111679724) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 206 64 62 26 270 8 32 cML_o8 rIL_o8 1050 40 214 6525662 111679724 = (11954217, 355810578) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 206 64 62 26 270 8 32 cML_o8 rIL_o8 1050 40 174 11954217 355810578 = (15716937, 672241018) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 206 64 62 26 270 8 32 cML_o8 rIL_o8 1050 40 134 15716937 672241018 = (17799658, 928338804) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 206 64 62 26 270 8 32 cML_o8 rIL_o8 1050 40 94 17799658 928338804 = (18344498, 1014813830) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 206 64 62 26 270 8 32 cML_o8 rIL_o8 1050 40 54 18344498 1014813830 = (18348538, 1015595172) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 206 64 62 26 270 8 32 cML_o8 rIL_o8 1050 40 14 18348538 1015595172 = (18348538, 1015595172) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 206 64 62 26 270 8 32 cML_o8 rIL_o8 1050 14 0 18348538 1015595172 = (18348538, 1015595172) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 206 64 62 26 270 8 = (18348538, 1015595172) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 64 + 270 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win1.lo win1.hi 1 (win1.ones 8) = true := by
  change rowCheck 2041 2500 1 ⟨151, 206, 64, 62, 26, 8, 30787⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win1.h0: S=46, D=63, w=19, t=19, u=8, g=1, A=68
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem hMF_h0 : cFastB 19 19 8 82 19 19 = 108 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem hML_h0 : buildCMid 19 19 8 82 (nmin (63 + 1) 19) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 108 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 63 19 19 8 = (5886, 212364, 70914) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 46 19 19 8 64 0 0 = 79829 := by decide +kernel
private theorem hTR_h0 : triRankFastB 46 63 19 19 8 = 79829 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 63 19 19 8 82 1 10 cML_h0 rIL_h0 108 40 61 0 0 = (136353, 1181206) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 63 19 19 8 82 1 10 cML_h0 rIL_h0 108 40 21 136353 1181206 = (197694, 3179070) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 63 19 19 8 82 1 10 cML_h0 rIL_h0 108 21 0 197694 3179070 = (197694, 3179070) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 63 19 19 8 82 1 = (197694, 3179070) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 19 + 82 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win1.lo win1.hi 2 (win1.h0) = true := by
  change rowCheck 2041 2500 2 ⟨46, 63, 19, 19, 8, 1, 68⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win1.h1: S=105, D=143, w=45, t=45, u=20, g=14, A=134
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543, 545]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526]
private theorem hMF_h1 : cFastB 45 45 20 188 45 45 = 546 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 546 = 23 := by decide +kernel
private theorem hML_h1 : buildCMid 45 45 20 188 (nmin (143 + 1) 45) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 14 546 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 143 45 45 20 = (66339, 5464186, 1918175) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 105 45 45 20 80 64 0 = 595365 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 105 45 45 20 64 0 595365 = 2031264 := by decide +kernel
private theorem hTR_h1 : triRankFastB 105 143 45 45 20 = 2031264 := by
  apply triRankFastB_of_chunk
  rw [show 143 + 1 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 143 45 45 20 188 14 23 cML_h1 rIL_h1 546 40 193 0 0 = (663201, 11959029) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 143 45 45 20 188 14 23 cML_h1 rIL_h1 546 40 153 663201 11959029 = (2541026, 74496756) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 143 45 45 20 188 14 23 cML_h1 rIL_h1 546 40 113 2541026 74496756 = (3584266, 148965336) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 143 45 45 20 188 14 23 cML_h1 rIL_h1 546 40 73 3584266 148965336 = (3808557, 172623090) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 143 45 45 20 188 14 23 cML_h1 rIL_h1 546 40 33 3808557 172623090 = (3808557, 172623090) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 143 45 45 20 188 14 23 cML_h1 rIL_h1 546 33 0 3808557 172623090 = (3808557, 172623090) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 143 45 45 20 188 14 = (3808557, 172623090) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 45 + 188 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win1.lo win1.hi 2 (win1.h1) = true := by
  change rowCheck 2041 2500 2 ⟨105, 143, 45, 45, 20, 14, 134⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win1_ok : windowCheck win1 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
