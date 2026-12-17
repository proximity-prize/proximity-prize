import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Window 5, o0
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
private theorem row_o0_ok : rowCheck win5.lo win5.hi 1 (win5.ones 0) = true := by
  change rowCheck 3151 3290 1 ⟨89, 121, 38, 37, 16, 0, 16226⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Window 5, o1
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 341, 358, 374, 389, 403, 416, 428, 439, 449, 458, 466, 473, 479, 484, 488, 491]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481]
private theorem hMF_o1 : cFastB 43 42 18 180 42 43 = 493 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 493 = 22 := by decide +kernel
private theorem hML_o1 : buildCMid 43 42 18 180 (nmin (137 + 1) 42) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 493 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 137 43 42 18 = (57456, 4531063, 1575803) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 101 43 42 18 80 58 0 = 569850 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 101 43 42 18 58 0 569850 = 1703803 := by decide +kernel
private theorem hTR_o1 : triRankFastB 101 137 43 42 18 = 1703803 := by
  apply triRankFastB_of_chunk
  rw [show 137 + 1 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 137 43 42 18 180 1 22 cML_o1 rIL_o1 493 40 183 0 0 = (704495, 3544482) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 137 43 42 18 180 1 22 cML_o1 rIL_o1 493 40 143 704495 3544482 = (2651939, 35992924) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 137 43 42 18 180 1 22 cML_o1 rIL_o1 493 40 103 2651939 35992924 = (3891797, 99702268) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 137 43 42 18 180 1 22 cML_o1 rIL_o1 493 40 63 3891797 99702268 = (4352967, 140243266) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 137 43 42 18 180 1 22 cML_o1 rIL_o1 493 40 23 4352967 140243266 = (4371039, 142382036) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 137 43 42 18 180 1 22 cML_o1 rIL_o1 493 23 0 4371039 142382036 = (4371039, 142382036) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 137 43 42 18 180 1 = (4371039, 142382036) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 43 + 180 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win5.lo win5.hi 1 (win5.ones 1) = true := by
  change rowCheck 3151 3290 1 ⟨101, 137, 43, 42, 18, 1, 52863⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Window 5, o2
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 419, 438, 456, 473, 489, 504, 518, 531, 543, 554, 564, 573, 581, 588, 594, 599, 603, 606, 608]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591]
private theorem hMF_o2 : cFastB 48 48 20 200 48 48 = 609 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 609 = 24 := by decide +kernel
private theorem hML_o2 : buildCMid 48 48 20 200 (nmin (152 + 1) 48) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 609 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 152 48 48 20 = (78561, 6880888, 2407454) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 112 48 48 20 80 73 0 = 633166 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 112 48 48 20 73 0 633166 = 2575629 := by decide +kernel
private theorem hTR_o2 : triRankFastB 112 152 48 48 20 = 2575629 := by
  apply triRankFastB_of_chunk
  rw [show 152 + 1 = 80 + 73 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 152 48 48 20 200 2 24 cML_o2 rIL_o2 609 40 208 0 0 = (788151, 4746936) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 152 48 48 20 200 2 24 cML_o2 rIL_o2 609 40 168 788151 4746936 = (3461006, 46909601) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 152 48 48 20 200 2 24 cML_o2 rIL_o2 609 40 128 3461006 46909601 = (5374947, 139960640) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 152 48 48 20 200 2 24 cML_o2 rIL_o2 609 40 88 5374947 139960640 = (6315386, 221509274) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 152 48 48 20 200 2 24 cML_o2 rIL_o2 609 40 48 6315386 221509274 = (6458560, 238567357) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 152 48 48 20 200 2 24 cML_o2 rIL_o2 609 40 8 6458560 238567357 = (6458560, 238567357) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 152 48 48 20 200 2 24 cML_o2 rIL_o2 609 8 0 6458560 238567357 = (6458560, 238567357) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 152 48 48 20 200 2 = (6458560, 238567357) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 48 + 200 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win5.lo win5.hi 1 (win5.ones 2) = true := by
  change rowCheck 3151 3290 1 ⟨112, 152, 48, 48, 20, 2, 16337⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Window 5, o3
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 482, 503, 523, 542, 560, 577, 593, 608, 622, 635, 647, 658, 668, 677, 685, 692, 698, 703, 707, 710]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711]
private theorem hMF_o3 : cFastB 52 51 22 218 51 52 = 712 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 712 = 26 := by decide +kernel
private theorem hML_o3 : buildCMid 52 51 22 218 (nmin (166 + 1) 51) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 712 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 166 52 51 22 = (100418, 9594427, 3339945) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 122 52 51 22 80 87 0 = 662445 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 122 52 51 22 80 7 662445 = 3567060 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 122 52 51 22 7 0 3567060 = 3576930 := by decide +kernel
private theorem hTR_o3 : triRankFastB 122 166 52 51 22 = 3576930 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 166 52 51 22 218 3 26 cML_o3 rIL_o3 712 40 230 0 0 = (865501, 6074444) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 166 52 51 22 218 3 26 cML_o3 rIL_o3 712 40 190 865501 6074444 = (4230695, 58456020) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 166 52 51 22 218 3 26 cML_o3 rIL_o3 712 40 150 4230695 58456020 = (6871749, 182037278) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 166 52 51 22 218 3 26 cML_o3 rIL_o3 712 40 110 6871749 182037278 = (8375349, 310646598) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 166 52 51 22 218 3 26 cML_o3 rIL_o3 712 40 70 8375349 310646598 = (8804524, 362523295) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 166 52 51 22 218 3 26 cML_o3 rIL_o3 712 40 30 8804524 362523295 = (8808834, 363184102) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 166 52 51 22 218 3 26 cML_o3 rIL_o3 712 30 0 8808834 363184102 = (8808834, 363184102) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 166 52 51 22 218 3 = (8808834, 363184102) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 52 + 218 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6
private theorem row_o3_ok : rowCheck win5.lo win5.hi 1 (win5.ones 3) = true := by
  change rowCheck 3151 3290 1 ⟨122, 166, 52, 51, 22, 3, 70936⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Window 5, o4
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 549, 572, 594, 615, 635, 654, 672, 689, 705, 720, 734, 747, 759, 770, 780, 789, 797, 804, 810, 815, 819, 822]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811]
private theorem hMF_o4 : cFastB 56 55 24 236 55 56 = 824 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 824 = 28 := by decide +kernel
private theorem hML_o4 : buildCMid 56 55 24 236 (nmin (180 + 1) 55) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 824 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 180 56 55 24 = (126100, 13053800, 4526500) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 132 56 55 24 80 101 0 = 689697 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 132 56 55 24 80 21 689697 = 4640996 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 132 56 55 24 21 0 4640996 = 4848203 := by decide +kernel
private theorem hTR_o4 : triRankFastB 132 180 56 55 24 = 4848203 := by
  apply triRankFastB_of_chunk
  rw [show 180 + 1 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 180 56 55 24 236 4 28 cML_o4 rIL_o4 824 40 252 0 0 = (942851, 7556652) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 180 56 55 24 236 4 28 cML_o4 rIL_o4 824 40 212 942851 7556652 = (5052820, 71178774) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 180 56 55 24 236 4 28 cML_o4 rIL_o4 824 40 172 5052820 71178774 = (8577948, 229188812) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 180 56 55 24 236 4 28 cML_o4 rIL_o4 824 40 132 8577948 229188812 = (10790228, 414576412) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 180 56 55 24 236 4 28 cML_o4 rIL_o4 824 40 92 10790228 414576412 = (11698859, 524561791) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 180 56 55 24 236 4 28 cML_o4 rIL_o4 824 40 52 11698859 524561791 = (11770398, 535500604) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 180 56 55 24 236 4 28 cML_o4 rIL_o4 824 40 12 11770398 535500604 = (11770398, 535500604) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 180 56 55 24 236 4 28 cML_o4 rIL_o4 824 12 0 11770398 535500604 = (11770398, 535500604) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 180 56 55 24 236 4 = (11770398, 535500604) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 56 + 236 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win5.lo win5.hi 1 (win5.ones 4) = true := by
  change rowCheck 3151 3290 1 ⟨132, 180, 56, 55, 24, 4, 118244⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Window 5, o5
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 647, 672, 696, 719, 741, 762, 782, 801, 819, 836, 852, 867, 881, 894, 906, 917, 927, 936, 944, 951, 957, 962, 966]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947]
private theorem hMF_o5 : cFastB 61 59 26 254 59 61 = 969 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 969 = 31 := by decide +kernel
private theorem hML_o5 : buildCMid 61 59 26 254 (nmin (193 + 1) 59) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 969 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 193 61 59 26 = (158521, 17626809, 6189291) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 142 61 59 26 80 114 0 = 772279 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 142 61 59 26 80 34 772279 = 5738554 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 142 61 59 26 34 0 5738554 = 6566437 := by decide +kernel
private theorem hTR_o5 : triRankFastB 142 193 61 59 26 = 6566437 := by
  apply triRankFastB_of_chunk
  rw [show 193 + 1 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 193 61 59 26 254 5 31 cML_o5 rIL_o5 969 40 275 0 0 = (1014251, 9140171) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 193 61 59 26 254 5 31 cML_o5 rIL_o5 969 40 235 1014251 9140171 = (5938154, 84589984) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 193 61 59 26 254 5 31 cML_o5 rIL_o5 969 40 195 5938154 84589984 = (10612028, 280804990) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 193 61 59 26 254 5 31 cML_o5 rIL_o5 969 40 155 10612028 280804990 = (13752088, 534652950) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 193 61 59 26 254 5 31 cML_o5 rIL_o5 969 40 115 13752088 534652950 = (15342974, 724230220) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 193 61 59 26 254 5 31 cML_o5 rIL_o5 969 40 75 15342974 724230220 = (15643404, 770249449) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 193 61 59 26 254 5 31 cML_o5 rIL_o5 969 40 35 15643404 770249449 = (15643404, 770249449) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 193 61 59 26 254 5 31 cML_o5 rIL_o5 969 35 0 15643404 770249449 = (15643404, 770249449) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 193 61 59 26 254 5 = (15643404, 770249449) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 61 + 254 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win5.lo win5.hi 1 (win5.ones 5) = true := by
  change rowCheck 3151 3290 1 ⟨142, 193, 61, 59, 26, 5, 74351⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Window 5, o6
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 686, 714, 741, 767, 792, 816, 839, 861, 882, 902, 921, 939, 956, 972, 987, 1001, 1014, 1026, 1037, 1047, 1056, 1064, 1071, 1077, 1082, 1086, 1089]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059]
private theorem hMF_o6 : cFastB 65 64 27 273 64 65 = 1091 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1091 = 33 := by decide +kernel
private theorem hML_o6 : buildCMid 65 64 27 273 (nmin (208 + 1) 64) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1091 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 208 65 64 27 = (192594, 23052302, 8002084) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 153 65 64 27 80 129 0 = 791811 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 153 65 64 27 80 49 791811 = 6385764 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 153 65 64 27 49 0 6385764 = 8603884 := by decide +kernel
private theorem hTR_o6 : triRankFastB 153 208 65 64 27 = 8603884 := by
  apply triRankFastB_of_chunk
  rw [show 208 + 1 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 208 65 64 27 273 6 33 cML_o6 rIL_o6 1091 40 298 0 0 = (1097551, 10985168) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 208 65 64 27 273 6 33 cML_o6 rIL_o6 1091 40 258 1097551 10985168 = (6806101, 100096254) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 208 65 64 27 273 6 33 cML_o6 rIL_o6 1091 40 218 6806101 100096254 = (12720513, 337867425) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 208 65 64 27 273 6 33 cML_o6 rIL_o6 1091 40 178 12720513 337867425 = (16922613, 669082285) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 208 65 64 27 273 6 33 cML_o6 rIL_o6 1091 40 138 16922613 669082285 = (19379113, 958490745) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 208 65 64 27 273 6 33 cML_o6 rIL_o6 1091 40 98 19379113 958490745 = (20179414, 1081969460) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 208 65 64 27 273 6 33 cML_o6 rIL_o6 1091 40 58 20179414 1081969460 = (20205170, 1086792564) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 208 65 64 27 273 6 33 cML_o6 rIL_o6 1091 40 18 20205170 1086792564 = (20205170, 1086792564) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 208 65 64 27 273 6 33 cML_o6 rIL_o6 1091 18 0 20205170 1086792564 = (20205170, 1086792564) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 208 65 64 27 273 6 = (20205170, 1086792564) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 65 + 273 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win5.lo win5.hi 1 (win5.ones 6) = true := by
  change rowCheck 3151 3290 1 ⟨153, 208, 65, 64, 27, 6, 153263⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Window 5, o7
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 795, 824, 852, 879, 905, 930, 954, 977, 999, 1020, 1040, 1059, 1077, 1094, 1110, 1125, 1139, 1152, 1164, 1175, 1185, 1194, 1202, 1209, 1215, 1220, 1224, 1227]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212]
private theorem hMF_o7 : cFastB 69 68 29 290 68 69 = 1229 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1229 = 35 := by decide +kernel
private theorem hML_o7 : buildCMid 69 68 29 290 (nmin (221 + 1) 68) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1229 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 221 69 68 29 = (230472, 29307985, 10182908) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 162 69 68 29 80 142 0 = 814002 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 162 69 68 29 80 62 814002 = 6842952 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 162 69 68 29 62 0 6842952 = 10847906 := by decide +kernel
private theorem hTR_o7 : triRankFastB 162 221 69 68 29 = 10847906 := by
  apply triRankFastB_of_chunk
  rw [show 221 + 1 = 80 + 142 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 142 = 80 + 62 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 221 69 68 29 290 7 35 cML_o7 rIL_o7 1229 40 319 0 0 = (1168951, 12866187) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 221 69 68 29 290 7 35 cML_o7 rIL_o7 1229 40 279 1168951 12866187 = (7610170, 115620024) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 221 69 68 29 290 7 35 cML_o7 rIL_o7 1229 40 239 7610170 115620024 = (14913053, 395661503) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 221 69 68 29 290 7 35 cML_o7 rIL_o7 1229 40 199 14913053 395661503 = (20309353, 808652723) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 221 69 68 29 290 7 35 cML_o7 rIL_o7 1229 40 159 20309353 808652723 = (23739253, 1205936743) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 221 69 68 29 290 7 35 cML_o7 rIL_o7 1229 40 119 23739253 1205936743 = (25226469, 1434325646) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 221 69 68 29 290 7 35 cML_o7 rIL_o7 1229 40 79 25226469 1434325646 = (25394301, 1465708822) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 221 69 68 29 290 7 35 cML_o7 rIL_o7 1229 40 39 25394301 1465708822 = (25394301, 1465708822) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 221 69 68 29 290 7 35 cML_o7 rIL_o7 1229 39 0 25394301 1465708822 = (25394301, 1465708822) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 221 69 68 29 290 7 = (25394301, 1465708822) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 69 + 290 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win5.lo win5.hi 1 (win5.ones 7) = true := by
  change rowCheck 3151 3290 1 ⟨162, 221, 69, 68, 29, 7, 43052⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Window 5, o8
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 881, 915, 948, 980, 1011, 1041, 1070, 1098, 1125, 1151, 1176, 1200, 1223, 1245, 1266, 1286, 1305, 1323, 1340, 1356, 1371, 1385, 1398, 1410, 1421, 1431, 1440, 1448, 1455, 1461, 1466, 1470, 1473, 1475]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452]
private theorem hMF_o8 : cFastB 75 75 35 305 75 75 = 1476 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1476 = 38 := by decide +kernel
private theorem hML_o8 : buildCMid 75 75 35 305 (nmin (230 + 1) 75) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1476 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 230 75 75 35 = (285606, 38016840, 13838910) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 169 75 75 35 80 151 0 = 1002541 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 169 75 75 35 80 71 1002541 = 8067911 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 169 75 75 35 71 0 8067911 = 13951470 := by decide +kernel
private theorem hTR_o8 : triRankFastB 169 230 75 75 35 = 13951470 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 80 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 151 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 230 75 75 35 305 8 38 cML_o8 rIL_o8 1476 40 340 0 0 = (1216551, 14605050) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 230 75 75 35 305 8 38 cML_o8 rIL_o8 1476 40 300 1216551 14605050 = (8319581, 129533788) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 230 75 75 35 305 8 38 cML_o8 rIL_o8 1476 40 260 8319581 129533788 = (17679021, 452792497) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 230 75 75 35 305 8 38 cML_o8 rIL_o8 1476 40 220 17679021 452792497 = (24817827, 962850659) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 230 75 75 35 305 8 38 cML_o8 rIL_o8 1476 40 180 24817827 962850659 = (29595347, 1492571659) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 230 75 75 35 305 8 38 cML_o8 rIL_o8 1476 40 140 29595347 1492571659 = (32017498, 1854122002) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 230 75 75 35 305 8 38 cML_o8 rIL_o8 1476 40 100 32017498 1854122002 = (32522968, 1947382890) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 230 75 75 35 305 8 38 cML_o8 rIL_o8 1476 40 60 32522968 1947382890 = (32523597, 1947522841) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 230 75 75 35 305 8 38 cML_o8 rIL_o8 1476 40 20 32523597 1947522841 = (32523597, 1947522841) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 230 75 75 35 305 8 38 cML_o8 rIL_o8 1476 20 0 32523597 1947522841 = (32523597, 1947522841) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 230 75 75 35 305 8 = (32523597, 1947522841) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 75 + 305 = 40 + 340 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 340 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win5.lo win5.hi 1 (win5.ones 8) = true := by
  change rowCheck 3151 3290 1 ⟨169, 230, 75, 75, 35, 8, 6996⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Window 5, h0
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem hMF_h0 : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 54 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 33 13 13 5 46 0 0 = 21180 := by decide +kernel
private theorem hTR_h0 : triRankFastB 33 45 13 13 5 = 21180 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 45 13 13 5 58 1 7 cML_h0 rIL_h0 54 40 31 0 0 = (45878, 477841) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 45 13 13 5 58 1 7 cML_h0 rIL_h0 54 31 0 45878 477841 = (49719, 601944) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 45 13 13 5 58 1 = (49719, 601944) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win5.lo win5.hi 2 (win5.h0) = true := by
  change rowCheck 3151 3290 2 ⟨33, 45, 13, 13, 5, 1, 73⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Window 5, h1
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442]
private theorem hMF_h1 : cFastB 41 41 17 170 41 41 = 450 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 450 = 21 := by decide +kernel
private theorem hML_h1 : buildCMid 41 41 17 170 (nmin (129 + 1) 41) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 450 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 129 41 41 17 = (49275, 3665550, 1287357) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 95 41 41 17 80 50 0 = 552213 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 95 41 41 17 50 0 552213 = 1369788 := by decide +kernel
private theorem hTR_h1 : triRankFastB 95 129 41 41 17 = 1369788 := by
  apply triRankFastB_of_chunk
  rw [show 129 + 1 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 129 41 41 17 170 12 21 cML_h1 rIL_h1 450 40 171 0 0 = (590447, 9482294) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 129 41 41 17 170 12 21 cML_h1 rIL_h1 450 40 131 590447 9482294 = (1922112, 54704974) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 129 41 41 17 170 12 21 cML_h1 rIL_h1 450 40 91 1922112 54704974 = (2537477, 98969183) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 129 41 41 17 170 12 21 cML_h1 rIL_h1 450 40 51 2537477 98969183 = (2592483, 104667291) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 129 41 41 17 170 12 21 cML_h1 rIL_h1 450 40 11 2592483 104667291 = (2592483, 104667291) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 129 41 41 17 170 12 21 cML_h1 rIL_h1 450 11 0 2592483 104667291 = (2592483, 104667291) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 129 41 41 17 170 12 = (2592483, 104667291) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 41 + 170 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win5.lo win5.hi 2 (win5.h1) = true := by
  change rowCheck 3151 3290 2 ⟨95, 129, 41, 41, 17, 12, 130⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win5_ok : windowCheck win5 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
