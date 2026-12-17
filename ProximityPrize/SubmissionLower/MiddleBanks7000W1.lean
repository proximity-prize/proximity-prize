import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win1.o0: S=100, D=136, w=43, t=43, u=20, g=0, A=41992
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 314, 333, 351, 368, 384, 399, 413, 426, 438, 449, 459, 468, 476, 483, 489, 494, 498, 501, 503]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484]
private theorem hMF_o0 : cFastB 43 43 20 179 43 43 = 504 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 504 = 22 := by decide +kernel
private theorem hML_o0 : buildCMid 43 43 20 179 (nmin (136 + 1) 43) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 504 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 136 43 43 20 = (58212, 4562880, 1613178) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 100 43 43 20 80 57 0 = 582768 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 100 43 43 20 57 0 582768 = 1699968 := by decide +kernel
private theorem hTR_o0 : triRankFastB 100 136 43 43 20 = 1699968 := by
  apply triRankFastB_of_chunk
  rw [show 136 + 1 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 182 0 0 = (704851, 2839688) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 142 704851 2839688 = (2716451, 32273455) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 102 2716451 32273455 = (4025645, 95506565) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 62 4025645 95506565 = (4536571, 138959116) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 22 4536571 138959116 = (4562766, 141981402) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 22 0 4562766 141981402 = (4562766, 141981402) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 136 43 43 20 179 0 = (4562766, 141981402) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 43 + 179 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win1.lo win1.hi 1 (win1.ones 0) = true := by
  change rowCheck 976 1250 1 ⟨100, 136, 43, 43, 20, 0, 41992⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win1.o1: S=107, D=146, w=45, t=45, u=21, g=1, A=13152
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 340, 360, 379, 397, 414, 430, 445, 459, 472, 484, 495, 505, 514, 522, 529, 535, 540, 544, 547, 549]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549]
private theorem hMF_o1 : cFastB 45 45 21 191 45 45 = 550 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 550 = 23 := by decide +kernel
private theorem hML_o1 : buildCMid 45 45 21 191 (nmin (146 + 1) 45) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 550 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 146 45 45 21 = (68475, 5743650, 1988448) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 107 45 45 21 80 67 0 = 577209 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 107 45 45 21 67 0 577209 = 2138405 := by decide +kernel
private theorem hTR_o1 : triRankFastB 107 146 45 45 21 = 2138405 := by
  apply triRankFastB_of_chunk
  rw [show 146 + 1 = 80 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 146 45 45 21 191 1 23 cML_o1 rIL_o1 550 40 196 0 0 = (758401, 3810840) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 146 45 45 21 191 1 23 cML_o1 rIL_o1 550 40 156 758401 3810840 = (3117121, 40023574) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 146 45 45 21 191 1 23 cML_o1 rIL_o1 550 40 116 3117121 40023574 = (4734455, 119261835) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 146 45 45 21 191 1 23 cML_o1 rIL_o1 550 40 76 4734455 119261835 = (5473694, 183326497) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 146 45 45 21 191 1 23 cML_o1 rIL_o1 550 40 36 5473694 183326497 = (5554769, 192889053) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 146 45 45 21 191 1 23 cML_o1 rIL_o1 550 36 0 5554769 192889053 = (5554769, 192889053) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 146 45 45 21 191 1 = (5554769, 192889053) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 45 + 191 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win1.lo win1.hi 1 (win1.ones 1) = true := by
  change rowCheck 976 1250 1 ⟨107, 146, 45, 45, 21, 1, 13152⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win1.o2: S=110, D=149, w=48, t=48, u=22, g=2, A=15084
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616]
private theorem hMF_o2 : cFastB 48 48 22 197 48 48 = 621 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_o2 : buildCMid 48 48 22 197 (nmin (149 + 1) 48) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 621 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 149 48 48 22 = (78246, 6735780, 2418588) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 110 48 48 22 80 70 0 = 670324 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 110 48 48 22 70 0 670324 = 2516869 := by decide +kernel
private theorem hTR_o2 : triRankFastB 110 149 48 48 22 = 2516869 := by
  apply triRankFastB_of_chunk
  rw [show 149 + 1 = 80 + 70 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 149 48 48 22 197 2 24 cML_o2 rIL_o2 621 40 205 0 0 = (770301, 4640319) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 149 48 48 22 197 2 24 cML_o2 rIL_o2 621 40 165 770301 4640319 = (3423172, 45875356) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 149 48 48 22 197 2 24 cML_o2 rIL_o2 621 40 125 3423172 45875356 = (5308109, 136745485) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 149 48 48 22 197 2 24 cML_o2 rIL_o2 621 40 85 5308109 136745485 = (6201179, 213616863) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 149 48 48 22 197 2 24 cML_o2 rIL_o2 621 40 45 6201179 213616863 = (6318459, 227456238) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 149 48 48 22 197 2 24 cML_o2 rIL_o2 621 40 5 6318459 227456238 = (6318459, 227456238) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 149 48 48 22 197 2 24 cML_o2 rIL_o2 621 5 0 6318459 227456238 = (6318459, 227456238) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 149 48 48 22 197 2 = (6318459, 227456238) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 48 + 197 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win1.lo win1.hi 1 (win1.ones 2) = true := by
  change rowCheck 976 1250 1 ⟨110, 149, 48, 48, 22, 2, 15084⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win1.o3: S=118, D=160, w=51, t=51, u=22, g=3, A=2408
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 459, 480, 500, 519, 537, 554, 570, 585, 599, 612, 624, 635, 645, 654, 662, 669, 675, 680, 684, 687, 689]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684]
private theorem hMF_o3 : cFastB 51 51 22 211 51 51 = 690 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 690 = 26 := by decide +kernel
private theorem hML_o3 : buildCMid 51 51 22 211 (nmin (160 + 1) 51) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 690 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 160 51 51 22 = (93495, 8630635, 3056263) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 118 51 51 22 80 81 0 = 685680 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 118 51 51 22 80 1 685680 = 3226117 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 118 51 51 22 1 0 3226117 = 3226235 := by decide +kernel
private theorem hTR_o3 : triRankFastB 118 160 51 51 22 = 3226235 := by
  apply triRankFastB_of_chunk
  rw [show 160 + 1 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 160 51 51 22 211 3 26 cML_o3 rIL_o3 690 40 222 0 0 = (829801, 5825510) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 160 51 51 22 211 3 26 cML_o3 rIL_o3 690 40 182 829801 5825510 = (3960674, 55551373) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 160 51 51 22 211 3 26 cML_o3 rIL_o3 690 40 142 3960674 55551373 = (6340289, 168940287) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 160 51 51 22 211 3 26 cML_o3 rIL_o3 690 40 102 6340289 168940287 = (7617094, 278941732) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 160 51 51 22 211 3 26 cML_o3 rIL_o3 690 40 62 7617094 278941732 = (7902294, 313242488) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 160 51 51 22 211 3 26 cML_o3 rIL_o3 690 40 22 7902294 313242488 = (7902434, 313264249) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 160 51 51 22 211 3 26 cML_o3 rIL_o3 690 22 0 7902434 313264249 = (7902434, 313264249) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 160 51 51 22 211 3 = (7902434, 313264249) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 51 + 211 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6
private theorem row_o3_ok : rowCheck win1.lo win1.hi 1 (win1.ones 3) = true := by
  change rowCheck 976 1250 1 ⟨118, 160, 51, 51, 22, 3, 2408⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win1.o4: S=120, D=164, w=51, t=50, u=24, g=4, A=67384
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 424, 447, 469, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672]
private theorem hMF_o4 : cFastB 51 50 24 215 50 51 = 699 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 699 = 26 := by decide +kernel
private theorem hML_o4 : buildCMid 51 50 24 215 (nmin (164 + 1) 50) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 699 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 164 51 50 24 = (97536, 9199045, 3211286) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 120 51 50 24 80 85 0 = 642810 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 120 51 50 24 80 5 642810 = 3396905 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 120 51 50 24 5 0 3396905 = 3401000 := by decide +kernel
private theorem hTR_o4 : triRankFastB 120 164 51 50 24 = 3401000 := by
  apply triRankFastB_of_chunk
  rw [show 164 + 1 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 164 51 50 24 215 4 26 cML_o4 rIL_o4 699 40 226 0 0 = (847651, 6797628) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 164 51 50 24 215 4 26 cML_o4 rIL_o4 699 40 186 847651 6797628 = (4083862, 62297802) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 164 51 50 24 215 4 26 cML_o4 rIL_o4 699 40 146 4083862 62297802 = (6550198, 184970018) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 164 51 50 24 215 4 26 cML_o4 rIL_o4 699 40 106 6550198 184970018 = (7898698, 304151918) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 164 51 50 24 215 4 26 cML_o4 rIL_o4 699 40 66 7898698 304151918 = (8222753, 343960911) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 164 51 50 24 215 4 26 cML_o4 rIL_o4 699 40 26 8222753 343960911 = (8223282, 344043983) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 164 51 50 24 215 4 26 cML_o4 rIL_o4 699 26 0 8223282 344043983 = (8223282, 344043983) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 164 51 50 24 215 4 = (8223282, 344043983) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 51 + 215 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  exact hPK_o4_6
private theorem row_o4_ok : rowCheck win1.lo win1.hi 1 (win1.ones 4) = true := by
  change rowCheck 976 1250 1 ⟨120, 164, 51, 50, 24, 4, 67384⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win1.o5: S=123, D=167, w=53, t=52, u=25, g=5, A=26668
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739]
private theorem hMF_o5 : cFastB 53 52 25 220 52 53 = 753 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 753 = 27 := by decide +kernel
private theorem hML_o5 : buildCMid 53 52 25 220 (nmin (167 + 1) 52) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 753 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 167 53 52 25 = (106576, 10262108, 3645774) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 123 53 52 25 80 88 0 = 708726 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 123 53 52 25 80 8 708726 = 3814390 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 123 53 52 25 8 0 3814390 = 3828520 := by decide +kernel
private theorem hTR_o5 : triRankFastB 123 167 53 52 25 = 3828520 := by
  apply triRankFastB_of_chunk
  rw [show 167 + 1 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 167 53 52 25 220 5 27 cML_o5 rIL_o5 753 40 233 0 0 = (859551, 7752057) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 167 53 52 25 220 5 27 cML_o5 rIL_o5 753 40 193 859551 7752057 = (4327469, 69048903) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 167 53 52 25 220 5 27 cML_o5 rIL_o5 753 40 153 4327469 69048903 = (7048723, 204220411) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 167 53 52 25 220 5 27 cML_o5 rIL_o5 753 40 113 7048723 204220411 = (8566143, 338371151) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 167 53 52 25 220 5 27 cML_o5 rIL_o5 753 40 73 8566143 338371151 = (8962708, 387310733) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 167 53 52 25 220 5 27 cML_o5 rIL_o5 753 40 33 8962708 387310733 = (8964622, 387611014) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 167 53 52 25 220 5 27 cML_o5 rIL_o5 753 33 0 8964622 387611014 = (8964622, 387611014) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 167 53 52 25 220 5 = (8964622, 387611014) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 53 + 220 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  exact hPK_o5_6
private theorem row_o5_ok : rowCheck win1.lo win1.hi 1 (win1.ones 5) = true := by
  change rowCheck 976 1250 1 ⟨123, 167, 53, 52, 25, 5, 26668⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win1.o6: S=129, D=175, w=56, t=55, u=25, g=6, A=3308
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807]
private theorem hMF_o6 : cFastB 56 55 25 231 55 56 = 831 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 831 = 28 := by decide +kernel
private theorem hML_o6 : buildCMid 56 55 25 231 (nmin (175 + 1) 55) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 831 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 175 56 55 25 = (123016, 12425580, 4429660) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 129 56 55 25 80 96 0 = 751238 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 129 56 55 25 80 16 751238 = 4535708 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 129 56 55 25 16 0 4535708 = 4631792 := by decide +kernel
private theorem hTR_o6 : triRankFastB 129 175 56 55 25 = 4631792 := by
  apply triRankFastB_of_chunk
  rw [show 175 + 1 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 175 56 55 25 231 6 28 cML_o6 rIL_o6 831 40 247 0 0 = (901201, 9026981) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 175 56 55 25 231 6 28 cML_o6 rIL_o6 831 40 207 901201 9026981 = (4813874, 79107090) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 175 56 55 25 231 6 28 cML_o6 rIL_o6 831 40 167 4813874 79107090 = (8071647, 237706146) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 175 56 55 25 231 6 28 cML_o6 rIL_o6 831 40 127 8071647 237706146 = (10002107, 406883686) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 175 56 55 25 231 6 28 cML_o6 rIL_o6 831 40 87 10002107 406883686 = (10645737, 486670794) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 175 56 55 25 231 6 28 cML_o6 rIL_o6 831 40 47 10645737 486670794 = (10664073, 489533698) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 175 56 55 25 231 6 28 cML_o6 rIL_o6 831 40 7 10664073 489533698 = (10664073, 489533698) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 175 56 55 25 231 6 28 cML_o6 rIL_o6 831 7 0 10664073 489533698 = (10664073, 489533698) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 175 56 55 25 231 6 = (10664073, 489533698) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 56 + 231 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win1.lo win1.hi 1 (win1.ones 6) = true := by
  change rowCheck 976 1250 1 ⟨129, 175, 56, 55, 25, 6, 3308⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win1.o7: S=134, D=182, w=57, t=57, u=25, g=7, A=3627
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 558, 582, 605, 627, 648, 668, 687, 705, 722, 738, 753, 767, 780, 792, 803, 813, 822, 830, 837, 843, 848, 852, 855, 857]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846]
private theorem hMF_o7 : cFastB 57 57 25 239 57 57 = 858 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 858 = 29 := by decide +kernel
private theorem hML_o7 : buildCMid 57 57 25 239 (nmin (182 + 1) 57) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 858 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 182 57 57 25 = (132561, 13889018, 4857034) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 134 57 57 25 80 103 0 = 728143 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 134 57 57 25 80 23 728143 = 4923364 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 134 57 57 25 23 0 4923364 = 5193614 := by decide +kernel
private theorem hTR_o7 : triRankFastB 134 182 57 57 25 = 5193614 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 182 57 57 25 239 7 29 cML_o7 rIL_o7 858 40 256 0 0 = (936901, 10319916) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 182 57 57 25 239 7 29 cML_o7 rIL_o7 858 40 216 936901 10319916 = (5106147, 88762247) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 182 57 57 25 239 7 29 cML_o7 rIL_o7 858 40 176 5106147 88762247 = (8663427, 265281598) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 182 57 57 25 239 7 29 cML_o7 rIL_o7 858 40 136 8663427 265281598 = (10850147, 459330298) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 182 57 57 25 239 7 29 cML_o7 rIL_o7 858 40 96 10850147 459330298 = (11684605, 564309872) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 182 57 57 25 239 7 29 cML_o7 rIL_o7 858 40 56 11684605 564309872 = (11730277, 571523254) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 182 57 57 25 239 7 29 cML_o7 rIL_o7 858 40 16 11730277 571523254 = (11730277, 571523254) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 182 57 57 25 239 7 29 cML_o7 rIL_o7 858 16 0 11730277 571523254 = (11730277, 571523254) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 182 57 57 25 239 7 = (11730277, 571523254) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 57 + 239 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  exact hPK_o7_7
private theorem row_o7_ok : rowCheck win1.lo win1.hi 1 (win1.ones 7) = true := by
  change rowCheck 976 1250 1 ⟨134, 182, 57, 57, 25, 7, 3627⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win1.o8: S=134, D=183, w=58, t=58, u=26, g=8, A=12705
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884]
private theorem hMF_o8 : cFastB 58 58 26 241 58 58 = 891 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem hML_o8 : buildCMid 58 58 26 241 (nmin (183 + 1) 58) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 891 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 183 58 58 26 = (138105, 14571711, 5157792) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 134 58 58 26 80 104 0 = 737274 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 134 58 58 26 80 24 737274 = 5055683 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 134 58 58 26 24 0 5055683 = 5359233 := by decide +kernel
private theorem hTR_o8 : triRankFastB 134 183 58 58 26 = 5359233 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 183 58 58 26 241 8 29 cML_o8 rIL_o8 891 40 259 0 0 = (936901, 11256817) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 183 58 58 26 241 8 29 cML_o8 rIL_o8 891 40 219 936901 11256817 = (5204088, 94992413) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 183 58 58 26 241 8 29 cML_o8 rIL_o8 891 40 179 5204088 94992413 = (8892186, 280566315) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 183 58 58 26 241 8 29 cML_o8 rIL_o8 891 40 139 8892186 280566315 = (11156846, 483155875) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 183 58 58 26 241 8 29 cML_o8 rIL_o8 891 40 99 11156846 483155875 = (12017260, 592052409) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 183 58 58 26 241 8 29 cML_o8 rIL_o8 891 40 59 12017260 592052409 = (12063317, 599369448) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 183 58 58 26 241 8 29 cML_o8 rIL_o8 891 40 19 12063317 599369448 = (12063317, 599369448) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 183 58 58 26 241 8 29 cML_o8 rIL_o8 891 19 0 12063317 599369448 = (12063317, 599369448) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 183 58 58 26 241 8 = (12063317, 599369448) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 58 + 241 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  exact hPK_o8_7
private theorem row_o8_ok : rowCheck win1.lo win1.hi 1 (win1.ones 8) = true := by
  change rowCheck 976 1250 1 ⟨134, 183, 58, 58, 26, 8, 12705⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win1.o9: S=159, D=220, w=74, t=74, u=32, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 891, 923, 954, 984, 1013, 1041, 1068, 1094, 1119, 1143, 1166, 1188, 1209, 1229, 1248, 1266, 1283, 1299, 1314, 1328, 1341, 1353, 1364, 1374, 1383, 1391, 1398, 1404, 1409, 1413, 1416, 1418]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403]
private theorem hMF_o9 : cFastB 74 74 32 294 74 74 = 1419 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1419 = 37 := by decide +kernel
private theorem hML_o9 : buildCMid 74 74 32 294 (nmin (220 + 1) 74) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1419 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 220 74 74 32 = (261096, 33377245, 12389850) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 159 74 74 32 80 141 0 = 947188 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 159 74 74 32 80 61 947188 = 7692689 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 159 74 74 32 61 0 7692689 = 11672693 := by decide +kernel
private theorem hTR_o9 : triRankFastB 159 220 74 74 32 = 11672693 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 328 0 0 = (1198701, 6000426) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 288 1198701 6000426 = (8123541, 69670851) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 248 8123541 69670851 = (17206693, 285540234) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 208 17206693 285540234 = (24370678, 690498060) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 168 24370678 690498060 = (29274058, 1159655720) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 128 29274058 1159655720 = (31913208, 1513483747) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 88 31913208 1513483747 = (32613128, 1632255656) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 48 32613128 1632255656 = (32622124, 1634093309) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 8 32622124 1634093309 = (32622124, 1634093309) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 8 0 32622124 1634093309 = (32622124, 1634093309) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 220 74 74 32 294 1 = (32622124, 1634093309) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 74 + 294 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win1.lo win1.hi 1 (win1.ones 9) = true := by
  change rowCheck 976 1250 1 ⟨159, 220, 74, 74, 32, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win1.h0: S=70, D=95, w=30, t=30, u=14, g=1, A=83
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 164, 177, 189, 200, 210, 219, 227, 234, 240, 245, 249, 252, 254]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem hMF_h0 : cFastB 30 30 14 125 30 30 = 255 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 255 = 15 := by decide +kernel
private theorem hML_h0 : buildCMid 30 30 14 125 (nmin (95 + 1) 30) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 255 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 95 30 30 14 = (20655, 1130585, 398170) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 70 30 30 14 80 16 0 = 377314 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 70 30 30 14 16 0 377314 = 425199 := by decide +kernel
private theorem hTR_h0 : triRankFastB 70 95 30 30 14 = 425199 := by
  apply triRankFastB_of_chunk
  rw [show 95 + 1 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 95 30 30 14 125 1 15 cML_h0 rIL_h0 255 40 115 0 0 = (398441, 2282344) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 95 30 30 14 125 1 15 cML_h0 rIL_h0 255 40 75 398441 2282344 = (933140, 16235746) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 95 30 30 14 125 1 15 cML_h0 rIL_h0 255 40 35 933140 16235746 = (1075811, 24785911) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 95 30 30 14 125 1 15 cML_h0 rIL_h0 255 35 0 1075811 24785911 = (1075886, 24792771) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 95 30 30 14 125 1 = (1075886, 24792771) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 30 + 125 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win1.lo win1.hi 2 (win1.h0) = true := by
  change rowCheck 976 1250 2 ⟨70, 95, 30, 30, 14, 1, 83⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win1.h1: S=122, D=166, w=53, t=53, u=24, g=18, A=151
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747]
private theorem hMF_h1 : cFastB 53 53 24 219 53 53 = 750 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_h1 : buildCMid 53 53 24 219 (nmin (166 + 1) 53) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 18 750 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 166 53 53 24 = (105375, 10094750, 3596450) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 122 53 53 24 80 87 0 = 706242 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 122 53 53 24 80 7 706242 = 3729346 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 122 53 53 24 7 0 3729346 = 3739216 := by decide +kernel
private theorem hTR_h1 : triRankFastB 122 166 53 53 24 = 3739216 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 166 53 53 24 219 18 27 cML_h1 rIL_h1 750 40 232 0 0 = (776251, 17095874) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 166 53 53 24 219 18 27 cML_h1 rIL_h1 750 40 192 776251 17095874 = (3766177, 116313220) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 166 53 53 24 219 18 27 cML_h1 rIL_h1 750 40 152 3766177 116313220 = (5857657, 261273800) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 166 53 53 24 219 18 27 cML_h1 rIL_h1 750 40 112 5857657 261273800 = (6750433, 357107001) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 166 53 53 24 219 18 27 cML_h1 rIL_h1 750 40 72 6750433 357107001 = (6809092, 365330029) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 166 53 53 24 219 18 27 cML_h1 rIL_h1 750 40 32 6809092 365330029 = (6809092, 365330029) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 166 53 53 24 219 18 27 cML_h1 rIL_h1 750 32 0 6809092 365330029 = (6809092, 365330029) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 166 53 53 24 219 18 = (6809092, 365330029) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 53 + 219 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win1.lo win1.hi 2 (win1.h1) = true := by
  change rowCheck 976 1250 2 ⟨122, 166, 53, 53, 24, 18, 151⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win1_ok : windowCheck win1 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
