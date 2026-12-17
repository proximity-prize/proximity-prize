import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Window 2, o0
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
private theorem row_o0_ok : rowCheck win2.lo win2.hi 1 (win2.ones 0) = true := by
  change rowCheck 2501 2800 1 ⟨89, 121, 38, 37, 16, 0, 13224⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Window 2, o1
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
private theorem row_o1_ok : rowCheck win2.lo win2.hi 1 (win2.ones 1) = true := by
  change rowCheck 2501 2800 1 ⟨99, 134, 42, 41, 18, 1, 38350⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Window 2, o2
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
private theorem row_o2_ok : rowCheck win2.lo win2.hi 1 (win2.ones 2) = true := by
  change rowCheck 2501 2800 1 ⟨107, 145, 46, 45, 20, 2, 55059⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Window 2, o3
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 413, 434, 454, 473, 491, 508, 524, 539, 553, 566, 578, 589, 599, 608, 616, 623, 629, 634, 638, 641]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632]
private theorem hMF_o3 : cFastB 49 48 22 207 48 49 = 643 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 643 = 25 := by decide +kernel
private theorem hML_o3 : buildCMid 49 48 22 207 (nmin (158 + 1) 48) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 643 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 158 49 48 22 = (86508, 7857329, 2726964) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 116 49 48 22 80 79 0 = 625006 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 116 49 48 22 79 0 625006 = 2931650 := by decide +kernel
private theorem hTR_o3 : triRankFastB 116 158 49 48 22 = 2931650 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  exact hTR_o3_1
private theorem hPK_o3_0 : pluckerChunk 158 49 48 22 207 3 25 cML_o3 rIL_o3 643 40 216 0 0 = (817901, 5742532) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 158 49 48 22 207 3 25 cML_o3 rIL_o3 643 40 176 817901 5742532 = (3731583, 54297643) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 158 49 48 22 207 3 25 cML_o3 rIL_o3 643 40 136 3731583 54297643 = (5868266, 160602393) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 158 49 48 22 207 3 25 cML_o3 rIL_o3 643 40 96 5868266 160602393 = (6976525, 258280862) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 158 49 48 22 207 3 25 cML_o3 rIL_o3 643 40 56 6976525 258280862 = (7188785, 284056025) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 158 49 48 22 207 3 25 cML_o3 rIL_o3 643 40 16 7188785 284056025 = (7188785, 284056025) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 158 49 48 22 207 3 25 cML_o3 rIL_o3 643 16 0 7188785 284056025 = (7188785, 284056025) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 158 49 48 22 207 3 = (7188785, 284056025) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 49 + 207 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6
private theorem row_o3_ok : rowCheck win2.lo win2.hi 1 (win2.ones 3) = true := by
  change rowCheck 2501 2800 1 ⟨116, 158, 49, 48, 22, 3, 55003⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Window 2, o4
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 491, 513, 534, 554, 573, 591, 608, 624, 639, 653, 666, 678, 689, 699, 708, 716, 723, 729, 734, 738, 741]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726]
private theorem hMF_o4 : cFastB 53 52 23 223 52 53 = 743 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 743 = 27 := by decide +kernel
private theorem hML_o4 : buildCMid 53 52 23 223 (nmin (170 + 1) 52) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 743 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 170 53 52 23 = (107390, 10501919, 3651530) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 125 53 52 23 80 91 0 = 672876 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 125 53 52 23 80 11 672876 = 3890437 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 125 53 52 23 11 0 3890437 = 3924042 := by decide +kernel
private theorem hTR_o4 : triRankFastB 125 170 53 52 23 = 3924042 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 170 53 52 23 223 4 27 cML_o4 rIL_o4 743 40 236 0 0 = (883351, 7082262) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 170 53 52 23 223 4 27 cML_o4 rIL_o4 743 40 196 883351 7082262 = (4431907, 65597673) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 170 53 52 23 223 4 27 cML_o4 rIL_o4 743 40 156 4431907 65597673 = (7261826, 201059171) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 170 53 52 23 223 4 27 cML_o4 rIL_o4 743 40 116 7261826 201059171 = (8904606, 343516511) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 170 53 52 23 223 4 27 cML_o4 rIL_o4 743 40 76 8904606 343516511 = (9410642, 405503342) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 170 53 52 23 223 4 27 cML_o4 rIL_o4 743 40 36 9410642 405503342 = (9419395, 406856445) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 170 53 52 23 223 4 27 cML_o4 rIL_o4 743 36 0 9419395 406856445 = (9419395, 406856445) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 170 53 52 23 223 4 = (9419395, 406856445) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 53 + 223 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  exact hPK_o4_6
private theorem row_o4_ok : rowCheck win2.lo win2.hi 1 (win2.ones 4) = true := by
  change rowCheck 2501 2800 1 ⟨125, 170, 53, 52, 23, 4, 35331⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Window 2, o5
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 550, 574, 597, 619, 640, 660, 679, 697, 714, 730, 745, 759, 772, 784, 795, 805, 814, 822, 829, 835, 840, 844, 847]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825]
private theorem hMF_o5 : cFastB 57 56 24 239 56 57 = 849 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 849 = 29 := by decide +kernel
private theorem hML_o5 : buildCMid 57 56 24 239 (nmin (182 + 1) 56) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 849 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 182 57 56 24 = (131199, 13743893, 4783768) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 134 57 56 24 80 103 0 = 720150 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 134 57 56 24 80 23 720150 = 4871867 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 134 57 56 24 23 0 4871867 = 5142117 := by decide +kernel
private theorem hTR_o5 : triRankFastB 134 182 57 56 24 = 5142117 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 182 57 56 24 239 5 29 cML_o5 rIL_o5 849 40 256 0 0 = (948801, 8552892) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 182 57 56 24 239 5 29 cML_o5 rIL_o5 849 40 216 948801 8552892 = (5159069, 77875236) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 182 57 56 24 239 5 29 cML_o5 rIL_o5 849 40 176 5159069 77875236 = (8804735, 245438480) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 182 57 56 24 239 5 29 cML_o5 rIL_o5 849 40 136 8804735 245438480 = (11097115, 440275160) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 182 57 56 24 239 5 29 cML_o5 rIL_o5 849 40 96 11097115 440275160 = (12044709, 556208006) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 182 57 56 24 239 5 29 cML_o5 rIL_o5 849 40 56 12044709 556208006 = (12121045, 567996352) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 182 57 56 24 239 5 29 cML_o5 rIL_o5 849 40 16 12121045 567996352 = (12121045, 567996352) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 182 57 56 24 239 5 29 cML_o5 rIL_o5 849 16 0 12121045 567996352 = (12121045, 567996352) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 182 57 56 24 239 5 = (12121045, 567996352) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 57 + 239 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win2.lo win2.hi 1 (win2.ones 5) = true := by
  change rowCheck 2501 2800 1 ⟨134, 182, 57, 56, 24, 5, 50695⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Window 2, o6
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929]
private theorem hMF_o6 : cFastB 60 59 27 249 59 60 = 951 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 951 = 30 := by decide +kernel
private theorem hML_o6 : buildCMid 60 59 27 249 (nmin (189 + 1) 59) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 951 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 189 60 59 27 = (152190, 16585981, 5879732) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 139 60 59 27 80 110 0 = 777716 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 139 60 59 27 80 30 777716 = 5579259 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 139 60 59 27 30 0 5579259 = 6160378 := by decide +kernel
private theorem hTR_o6 : triRankFastB 139 189 60 59 27 = 6160378 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 189 60 59 27 249 6 30 cML_o6 rIL_o6 951 40 269 0 0 = (984501, 9857727) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 189 60 59 27 249 6 30 cML_o6 rIL_o6 951 40 229 984501 9857727 = (5696174, 88248347) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 189 60 59 27 249 6 30 cML_o6 rIL_o6 951 40 189 5696174 88248347 = (10044275, 282275275) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 189 60 59 27 249 6 30 cML_o6 rIL_o6 951 40 149 10044275 282275275 = (12880615, 519479455) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 189 60 59 27 249 6 30 cML_o6 rIL_o6 951 40 109 12880615 519479455 = (14200080, 679899952) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 189 60 59 27 249 6 30 cML_o6 rIL_o6 951 40 69 14200080 679899952 = (14376166, 707116536) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 189 60 59 27 249 6 30 cML_o6 rIL_o6 951 40 29 14376166 707116536 = (14376166, 707116536) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 189 60 59 27 249 6 30 cML_o6 rIL_o6 951 29 0 14376166 707116536 = (14376166, 707116536) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 189 60 59 27 249 6 = (14376166, 707116536) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 60 + 249 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win2.lo win2.hi 1 (win2.ones 6) = true := by
  change rowCheck 2501 2800 1 ⟨139, 189, 60, 59, 27, 6, 27382⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Window 2, o7
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 686, 713, 739, 764, 788, 811, 833, 854, 874, 893, 911, 928, 944, 959, 973, 986, 998, 1009, 1019, 1028, 1036, 1043, 1049, 1054, 1058, 1061, 1063]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038]
private theorem hMF_o7 : cFastB 64 64 27 265 64 64 = 1064 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1064 = 32 := by decide +kernel
private theorem hML_o7 : buildCMid 64 64 27 265 (nmin (201 + 1) 64) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1064 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 201 64 64 27 = (180880, 20973834, 7411488) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 148 64 64 27 80 122 0 = 822084 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 148 64 64 27 80 42 822084 = 6312141 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 148 64 64 27 42 0 6312141 = 7801105 := by decide +kernel
private theorem hTR_o7 : triRankFastB 148 201 64 64 27 = 7801105 := by
  apply triRankFastB_of_chunk
  rw [show 201 + 1 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 201 64 64 27 265 7 32 cML_o7 rIL_o7 1064 40 289 0 0 = (1049951, 11560407) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 201 64 64 27 265 7 32 cML_o7 rIL_o7 1064 40 249 1049951 11560407 = (6414899, 102199287) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 201 64 64 27 265 7 32 cML_o7 rIL_o7 1064 40 209 6414899 102199287 = (11789026, 332409692) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 201 64 64 27 265 7 32 cML_o7 rIL_o7 1064 40 169 11789026 332409692 = (15481706, 634162492) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 201 64 64 27 265 7 32 cML_o7 rIL_o7 1064 40 129 15481706 634162492 = (17472067, 873837219) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 201 64 64 27 265 7 32 cML_o7 rIL_o7 1064 40 89 17472067 873837219 = (17948317, 947994120) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 201 64 64 27 265 7 32 cML_o7 rIL_o7 1064 40 49 17948317 947994120 = (17950007, 948317131) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 201 64 64 27 265 7 32 cML_o7 rIL_o7 1064 40 9 17950007 948317131 = (17950007, 948317131) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 201 64 64 27 265 7 32 cML_o7 rIL_o7 1064 9 0 17950007 948317131 = (17950007, 948317131) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 201 64 64 27 265 7 = (17950007, 948317131) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 64 + 265 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win2.lo win2.hi 1 (win2.ones 7) = true := by
  change rowCheck 2501 2800 1 ⟨148, 201, 64, 64, 27, 7, 55916⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Window 2, o8
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 743, 772, 800, 827, 853, 878, 902, 925, 947, 968, 988, 1007, 1025, 1042, 1058, 1073, 1087, 1100, 1112, 1123, 1133, 1142, 1150, 1157, 1163, 1168, 1172, 1175]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152]
private theorem hMF_o8 : cFastB 67 66 30 276 66 67 = 1177 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1177 = 34 := by decide +kernel
private theorem hML_o8 : buildCMid 67 66 30 276 (nmin (209 + 1) 66) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1177 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 209 67 66 30 = (207774, 25072255, 8963059) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 154 67 66 30 80 130 0 = 880995 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 154 67 66 30 80 50 880995 = 6912954 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 154 67 66 30 50 0 6912954 = 9319323 := by decide +kernel
private theorem hTR_o8 : triRankFastB 154 209 67 66 30 = 9319323 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 209 67 66 30 276 8 34 cML_o8 rIL_o8 1177 40 303 0 0 = (1091601, 13109031) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 209 67 66 30 276 8 34 cML_o8 rIL_o8 1177 40 263 1091601 13109031 = (6969080, 114517356) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 209 67 66 30 276 8 34 cML_o8 rIL_o8 1177 40 223 6969080 114517356 = (13286731, 377034913) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 209 67 66 30 276 8 34 cML_o8 rIL_o8 1177 40 183 13286731 377034913 = (17754151, 735558493) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 209 67 66 30 276 8 34 cML_o8 rIL_o8 1177 40 143 17754151 735558493 = (20338371, 1043709273) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 209 67 66 30 276 8 34 cML_o8 rIL_o8 1177 40 103 20338371 1043709273 = (21148021, 1169757735) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 209 67 66 30 276 8 34 cML_o8 rIL_o8 1177 40 63 21148021 1169757735 = (21169837, 1173883555) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 209 67 66 30 276 8 34 cML_o8 rIL_o8 1177 40 23 21169837 1173883555 = (21169837, 1173883555) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 209 67 66 30 276 8 34 cML_o8 rIL_o8 1177 23 0 21169837 1173883555 = (21169837, 1173883555) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 209 67 66 30 276 8 = (21169837, 1173883555) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 67 + 276 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win2.lo win2.hi 1 (win2.ones 8) = true := by
  change rowCheck 2501 2800 1 ⟨154, 209, 67, 66, 30, 8, 25477⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Window 2, h0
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
  change rowCheck 2501 2800 2 ⟨39, 53, 16, 16, 6, 1, 75⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Window 2, h1
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540]
private theorem hMF_h1 : cFastB 46 46 20 192 46 46 = 567 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 567 = 23 := by decide +kernel
private theorem hML_h1 : buildCMid 46 46 20 192 (nmin (146 + 1) 46) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 567 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 146 46 46 20 = (70308, 5913432, 2074016) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 107 46 46 20 80 67 0 = 600621 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 107 46 46 20 67 0 600621 = 2187504 := by decide +kernel
private theorem hTR_h1 : triRankFastB 107 146 46 46 20 = 2187504 := by
  apply triRankFastB_of_chunk
  rw [show 146 + 1 = 80 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 146 46 46 20 192 15 23 cML_h1 rIL_h1 567 40 198 0 0 = (675101, 12848008) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 146 46 46 20 192 15 23 cML_h1 rIL_h1 567 40 158 675101 12848008 = (2662021, 80074114) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 146 46 46 20 192 15 23 cML_h1 rIL_h1 567 40 118 2662021 80074114 = (3795561, 161480054) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 146 46 46 20 192 15 23 cML_h1 rIL_h1 567 40 78 3795561 161480054 = (4064741, 190139843) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 146 46 46 20 192 15 23 cML_h1 rIL_h1 567 40 38 4064741 190139843 = (4064741, 190139843) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 146 46 46 20 192 15 23 cML_h1 rIL_h1 567 38 0 4064741 190139843 = (4064741, 190139843) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 146 46 46 20 192 15 = (4064741, 190139843) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 46 + 192 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win2.lo win2.hi 2 (win2.h1) = true := by
  change rowCheck 2501 2800 2 ⟨107, 146, 46, 46, 20, 15, 145⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win2_ok : windowCheck win2 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
