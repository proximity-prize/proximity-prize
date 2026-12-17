import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Window 1, o0
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 271, 286, 300, 313, 325, 336, 346, 355, 363, 370, 376, 381, 385, 388]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380]
private theorem hMF_o0 : cFastB 38 37 16 159 37 38 = 390 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 390 = 19 := by decide +kernel
private theorem hML_o0 : buildCMid 38 37 16 159 (nmin (121 + 1) 37) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 390 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 121 38 37 16 = (40189, 2799138, 973543) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 89 38 37 16 80 42 0 = 504507 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 89 38 37 16 42 0 504507 = 1048190 := by decide +kernel
private theorem hTR_o0 : triRankFastB 89 121 38 37 16 = 1048190 := by
  apply triRankFastB_of_chunk
  rw [show 121 + 1 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 121 38 37 16 159 0 19 cML_o0 rIL_o0 390 40 157 0 0 = (610378, 2484392) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 121 38 37 16 159 0 19 cML_o0 rIL_o0 390 40 117 610378 2484392 = (1922647, 26007902) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 121 38 37 16 159 0 19 cML_o0 rIL_o0 390 40 77 1922647 26007902 = (2645647, 64772602) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 121 38 37 16 159 0 19 cML_o0 rIL_o0 390 40 37 2645647 64772602 = (2797847, 77978165) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 121 38 37 16 159 0 19 cML_o0 rIL_o0 390 37 0 2797847 77978165 = (2797847, 77978165) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 121 38 37 16 159 0 = (2797847, 77978165) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 38 + 159 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  exact hPK_o0_4
private theorem row_o0_ok : rowCheck win1.lo win1.hi 1 (win1.ones 0) = true := by
  change rowCheck 2041 2500 1 ⟨89, 121, 38, 37, 16, 0, 11537⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Window 1, o1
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
private theorem row_o1_ok : rowCheck win1.lo win1.hi 1 (win1.ones 1) = true := by
  change rowCheck 2041 2500 1 ⟨97, 132, 41, 40, 18, 1, 97285⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Window 1, o2
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543]
private theorem hMF_o2 : cFastB 46 45 20 191 45 46 = 566 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 566 = 23 := by decide +kernel
private theorem hML_o2 : buildCMid 46 45 20 191 (nmin (145 + 1) 45) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 566 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 145 46 45 20 = (69641, 5821100, 2052245) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 107 46 45 20 80 66 0 = 622437 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 107 46 45 20 66 0 622437 = 2185025 := by decide +kernel
private theorem hTR_o2 : triRankFastB 107 145 46 45 20 = 2185025 := by
  apply triRankFastB_of_chunk
  rw [show 145 + 1 = 80 + 66 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 145 46 45 20 191 2 23 cML_o2 rIL_o2 566 40 197 0 0 = (746501, 4498163) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 145 46 45 20 191 2 23 cML_o2 rIL_o2 566 40 157 746501 4498163 = (3103369, 43661319) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 145 46 45 20 191 2 23 cML_o2 rIL_o2 566 40 117 3103369 43661319 = (4697678, 124307014) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 145 46 45 20 191 2 23 cML_o2 rIL_o2 566 40 77 4697678 124307014 = (5389838, 185227280) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 145 46 45 20 191 2 23 cML_o2 rIL_o2 566 40 37 5389838 185227280 = (5450249, 192422412) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 145 46 45 20 191 2 23 cML_o2 rIL_o2 566 37 0 5450249 192422412 = (5450249, 192422412) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 145 46 45 20 191 2 = (5450249, 192422412) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 46 + 191 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  exact hPK_o2_5
private theorem row_o2_ok : rowCheck win1.lo win1.hi 1 (win1.ones 2) = true := by
  change rowCheck 2041 2500 1 ⟨107, 145, 46, 45, 20, 2, 3974⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Window 1, o3
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 406, 426, 445, 463, 480, 496, 511, 525, 538, 550, 561, 571, 580, 588, 595, 601, 606, 610, 613, 615]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607]
private theorem hMF_o3 : cFastB 48 48 21 202 48 48 = 616 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 616 = 24 := by decide +kernel
private theorem hML_o3 : buildCMid 48 48 21 202 (nmin (154 + 1) 48) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 616 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 154 48 48 21 = (80696, 7149450, 2487023) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 113 48 48 21 80 75 0 = 616242 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 113 48 48 21 75 0 616242 = 2659591 := by decide +kernel
private theorem hTR_o3 : triRankFastB 113 154 48 48 21 = 2659591 := by
  apply triRankFastB_of_chunk
  rw [show 154 + 1 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  exact hTR_o3_1
private theorem hPK_o3_0 : pluckerChunk 154 48 48 21 202 3 24 cML_o3 rIL_o3 616 40 210 0 0 = (794101, 5576576) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 154 48 48 21 202 3 24 cML_o3 rIL_o3 616 40 170 794101 5576576 = (3507890, 52144004) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 154 48 48 21 202 3 24 cML_o3 rIL_o3 616 40 130 3507890 52144004 = (5439362, 150288028) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 154 48 48 21 202 3 24 cML_o3 rIL_o3 616 40 90 5439362 150288028 = (6385777, 234455112) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 154 48 48 21 202 3 24 cML_o3 rIL_o3 616 40 50 6385777 234455112 = (6527013, 251590213) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 154 48 48 21 202 3 24 cML_o3 rIL_o3 616 40 10 6527013 251590213 = (6527013, 251590213) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 154 48 48 21 202 3 24 cML_o3 rIL_o3 616 10 0 6527013 251590213 = (6527013, 251590213) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 154 48 48 21 202 3 = (6527013, 251590213) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 48 + 202 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6
private theorem row_o3_ok : rowCheck win1.lo win1.hi 1 (win1.ones 3) = true := by
  change rowCheck 2041 2500 1 ⟨113, 154, 48, 48, 21, 3, 12464⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Window 1, o4
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 467, 489, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699]
private theorem hMF_o4 : cFastB 52 50 23 216 50 52 = 717 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 717 = 26 := by decide +kernel
private theorem hML_o4 : buildCMid 52 50 23 216 (nmin (164 + 1) 50) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 717 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 164 52 50 23 = (99739, 9426666, 3327242) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 121 52 50 23 80 85 0 = 692325 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 121 52 50 23 80 5 692325 = 3531983 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 121 52 50 23 5 0 3531983 = 3536113 := by decide +kernel
private theorem hTR_o4 : triRankFastB 121 164 52 50 23 = 3536113 := by
  apply triRankFastB_of_chunk
  rw [show 164 + 1 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 164 52 50 23 216 4 26 cML_o4 rIL_o4 717 40 228 0 0 = (847651, 6797628) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 164 52 50 23 216 4 26 cML_o4 rIL_o4 717 40 188 847651 6797628 = (4144340, 62382164) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 164 52 50 23 216 4 26 cML_o4 rIL_o4 717 40 148 4144340 62382164 = (6686327, 186683812) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 164 52 50 23 216 4 26 cML_o4 rIL_o4 717 40 108 6686327 186683812 = (8081987, 308868252) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 164 52 50 23 216 4 26 cML_o4 rIL_o4 717 40 68 8081987 308868252 = (8424402, 350698372) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 164 52 50 23 216 4 26 cML_o4 rIL_o4 717 40 28 8424402 350698372 = (8425201, 350823138) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 164 52 50 23 216 4 26 cML_o4 rIL_o4 717 28 0 8425201 350823138 = (8425201, 350823138) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 164 52 50 23 216 4 = (8425201, 350823138) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 52 + 216 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  exact hPK_o4_6
private theorem row_o4_ok : rowCheck win1.lo win1.hi 1 (win1.ones 4) = true := by
  change rowCheck 2041 2500 1 ⟨121, 164, 52, 50, 23, 4, 21555⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Window 1, o5
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 539, 561, 582, 602, 621, 639, 656, 672, 687, 701, 714, 726, 737, 747, 756, 764, 771, 777, 782, 786, 789]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767]
private theorem hMF_o5 : cFastB 55 54 23 230 54 55 = 791 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 791 = 28 := by decide +kernel
private theorem hML_o5 : buildCMid 55 54 23 230 (nmin (175 + 1) 54) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 791 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 175 55 54 23 = (117491, 11839421, 4128905) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 129 55 54 23 80 96 0 = 706433 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 129 55 54 23 80 16 706433 = 4342773 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 129 55 54 23 16 0 4342773 = 4438857 := by decide +kernel
private theorem hTR_o5 : triRankFastB 129 175 55 54 23 = 4438857 := by
  apply triRankFastB_of_chunk
  rw [show 175 + 1 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 175 55 54 23 230 5 28 cML_o5 rIL_o5 791 40 245 0 0 = (907151, 8179169) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 175 55 54 23 230 5 28 cML_o5 rIL_o5 791 40 205 907151 8179169 = (4718456, 73574379) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 175 55 54 23 230 5 28 cML_o5 rIL_o5 791 40 165 4718456 73574379 = (7855871, 224279629) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 175 55 54 23 230 5 28 cML_o5 rIL_o5 791 40 125 7855871 224279629 = (9729971, 387331109) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 175 55 54 23 230 5 28 cML_o5 rIL_o5 791 40 85 9729971 387331109 = (10374146, 466850328) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 175 55 54 23 230 5 28 cML_o5 rIL_o5 791 40 45 10374146 466850328 = (10395414, 470155198) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 175 55 54 23 230 5 28 cML_o5 rIL_o5 791 40 5 10395414 470155198 = (10395414, 470155198) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 175 55 54 23 230 5 28 cML_o5 rIL_o5 791 5 0 10395414 470155198 = (10395414, 470155198) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 175 55 54 23 230 5 = (10395414, 470155198) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 55 + 230 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win1.lo win1.hi 1 (win1.ones 5) = true := by
  change rowCheck 2041 2500 1 ⟨129, 175, 55, 54, 23, 5, 69761⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Window 1, o6
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 584, 608, 631, 653, 674, 694, 713, 731, 748, 764, 779, 793, 806, 818, 829, 839, 848, 856, 863, 869, 874, 878]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867]
private theorem hMF_o6 : cFastB 58 56 25 242 56 58 = 881 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 881 = 29 := by decide +kernel
private theorem hML_o6 : buildCMid 58 56 25 242 (nmin (184 + 1) 56) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 881 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 184 58 56 25 = (137521, 14573156, 5109820) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 135 58 56 25 80 105 0 = 727556 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 135 58 56 25 80 25 727556 = 5057503 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 135 58 56 25 25 0 5057503 = 5399728 := by decide +kernel
private theorem hTR_o6 : triRankFastB 135 184 58 56 25 = 5399728 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 184 58 56 25 242 6 29 cML_o6 rIL_o6 881 40 260 0 0 = (954751, 9561032) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 184 58 56 25 242 6 29 cML_o6 rIL_o6 881 40 220 954751 9561032 = (5293759, 84788457) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 184 58 56 25 242 6 29 cML_o6 rIL_o6 881 40 180 5293759 84788457 = (9099681, 263281723) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 184 58 56 25 242 6 29 cML_o6 rIL_o6 881 40 140 9099681 263281723 = (11500621, 469716043) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 184 58 56 25 242 6 29 cML_o6 rIL_o6 881 40 100 11500621 469716043 = (12504222, 593584238) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 184 58 56 25 242 6 29 cML_o6 rIL_o6 881 40 60 12504222 593584238 = (12588800, 606750091) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 184 58 56 25 242 6 29 cML_o6 rIL_o6 881 40 20 12588800 606750091 = (12588800, 606750091) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 184 58 56 25 242 6 29 cML_o6 rIL_o6 881 20 0 12588800 606750091 = (12588800, 606750091) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 184 58 56 25 242 6 = (12588800, 606750091) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 58 + 242 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win1.lo win1.hi 1 (win1.ones 6) = true := by
  change rowCheck 2041 2500 1 ⟨135, 184, 58, 56, 25, 6, 37094⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Window 1, o7
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 647, 672, 696, 719, 741, 762, 782, 801, 819, 836, 852, 867, 881, 894, 906, 917, 927, 936, 944, 951, 957, 962, 966]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940]
private theorem hMF_o7 : cFastB 61 59 26 254 59 61 = 969 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 969 = 31 := by decide +kernel
private theorem hML_o7 : buildCMid 61 59 26 254 (nmin (193 + 1) 59) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 969 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 193 61 59 26 = (158521, 17626809, 6189291) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 142 61 59 26 80 114 0 = 772279 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 142 61 59 26 80 34 772279 = 5738554 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 142 61 59 26 34 0 5738554 = 6566437 := by decide +kernel
private theorem hTR_o7 : triRankFastB 142 193 61 59 26 = 6566437 := by
  apply triRankFastB_of_chunk
  rw [show 193 + 1 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 193 61 59 26 254 7 31 cML_o7 rIL_o7 969 40 275 0 0 = (1002351, 11038095) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 193 61 59 26 254 7 31 cML_o7 rIL_o7 969 40 235 1002351 11038095 = (5849104, 96589746) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 193 61 59 26 254 7 31 cML_o7 rIL_o7 969 40 195 5849104 96589746 = (10373164, 303907589) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 193 61 59 26 254 7 31 cML_o7 rIL_o7 969 40 155 10373164 303907589 = (13355384, 557218589) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 193 61 59 26 254 7 31 cML_o7 rIL_o7 969 40 115 13355384 557218589 = (14789535, 733795225) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 193 61 59 26 254 7 31 cML_o7 rIL_o7 969 40 75 14789535 733795225 = (15005124, 767558428) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 193 61 59 26 254 7 31 cML_o7 rIL_o7 969 40 35 15005124 767558428 = (15005124, 767558428) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 193 61 59 26 254 7 31 cML_o7 rIL_o7 969 35 0 15005124 767558428 = (15005124, 767558428) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 193 61 59 26 254 7 = (15005124, 767558428) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 61 + 254 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  exact hPK_o7_7
private theorem row_o7_ok : rowCheck win1.lo win1.hi 1 (win1.ones 7) = true := by
  change rowCheck 2041 2500 1 ⟨142, 193, 61, 59, 26, 7, 70536⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Window 1, o8
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 648, 675, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048]
private theorem hMF_o8 : cFastB 65 64 26 275 64 65 = 1079 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1079 = 32 := by decide +kernel
private theorem hML_o8 : buildCMid 65 64 26 275 (nmin (210 + 1) 64) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1079 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 210 65 64 26 = (192634, 23249785, 7967804) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 154 65 64 26 80 131 0 = 753463 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 154 65 64 26 80 51 753463 = 6229014 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 154 65 64 26 51 0 6229014 = 8642334 := by decide +kernel
private theorem hTR_o8 : triRankFastB 154 210 65 64 26 = 8642334 := by
  apply triRankFastB_of_chunk
  rw [show 210 + 1 = 80 + 131 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 131 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 210 65 64 26 275 8 32 cML_o8 rIL_o8 1079 40 300 0 0 = (1097551, 13180270) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 210 65 64 26 275 8 32 cML_o8 rIL_o8 1079 40 260 1097551 13180270 = (6755418, 114534474) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 210 65 64 26 275 8 32 cML_o8 rIL_o8 1079 40 220 6755418 114534474 = (12525294, 368648365) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 210 65 64 26 275 8 32 cML_o8 rIL_o8 1079 40 180 12525294 368648365 = (16587674, 706154665) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 210 65 64 26 275 8 32 cML_o8 rIL_o8 1079 40 140 16587674 706154665 = (18923654, 991380965) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 210 65 64 26 275 8 32 cML_o8 rIL_o8 1079 40 100 18923654 991380965 = (19632090, 1103665298) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 210 65 64 26 275 8 32 cML_o8 rIL_o8 1079 40 60 19632090 1103665298 = (19646706, 1106473807) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 210 65 64 26 275 8 32 cML_o8 rIL_o8 1079 40 20 19646706 1106473807 = (19646706, 1106473807) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 210 65 64 26 275 8 32 cML_o8 rIL_o8 1079 20 0 19646706 1106473807 = (19646706, 1106473807) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 210 65 64 26 275 8 = (19646706, 1106473807) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 65 + 275 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win1.lo win1.hi 1 (win1.ones 8) = true := by
  change rowCheck 2041 2500 1 ⟨154, 210, 65, 64, 26, 8, 25901⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Window 1, h0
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
  change rowCheck 2041 2500 2 ⟨46, 63, 19, 19, 8, 1, 69⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Window 1, h1
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526]
private theorem hMF_h1 : cFastB 45 44 20 188 44 45 = 545 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 545 = 23 := by decide +kernel
private theorem hML_h1 : buildCMid 45 44 20 188 (nmin (143 + 1) 44) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 14 545 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 143 45 44 20 = (66240, 5454880, 1913720) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 105 45 44 20 80 64 0 = 593978 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 105 45 44 20 64 0 593978 = 2028908 := by decide +kernel
private theorem hTR_h1 : triRankFastB 105 143 45 44 20 = 2028908 := by
  apply triRankFastB_of_chunk
  rw [show 143 + 1 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 143 45 44 20 188 14 23 cML_h1 rIL_h1 545 40 193 0 0 = (663201, 11959029) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 143 45 44 20 188 14 23 cML_h1 rIL_h1 545 40 153 663201 11959029 = (2537771, 74462211) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 143 45 44 20 188 14 23 cML_h1 rIL_h1 545 40 113 2537771 74462211 = (3578671, 148818911) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 143 45 44 20 188 14 23 cML_h1 rIL_h1 545 40 73 3578671 148818911 = (3802221, 172406670) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 143 45 44 20 188 14 23 cML_h1 rIL_h1 545 40 33 3802221 172406670 = (3802221, 172406670) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 143 45 44 20 188 14 23 cML_h1 rIL_h1 545 33 0 3802221 172406670 = (3802221, 172406670) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 143 45 44 20 188 14 = (3802221, 172406670) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 45 + 188 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win1.lo win1.hi 2 (win1.h1) = true := by
  change rowCheck 2041 2500 2 ⟨105, 143, 45, 44, 20, 14, 136⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win1_ok : windowCheck win1 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
