import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win4.o0: S=100, D=136, w=43, t=43, u=20, g=0, A=72202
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
private theorem row_o0_ok : rowCheck win4.lo win4.hi 1 (win4.ones 0) = true := by
  change rowCheck 1751 2100 1 ⟨100, 136, 43, 43, 20, 0, 72202⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win4.o1: S=109, D=148, w=47, t=47, u=22, g=1, A=14824
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 367, 388, 408, 427, 445, 462, 478, 493, 507, 520, 532, 543, 553, 562, 570, 577, 583, 588, 592, 595, 597]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597]
private theorem hMF_o1 : cFastB 47 47 22 195 47 47 = 598 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 598 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 47 47 22 195 (nmin (148 + 1) 47) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 598 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 148 47 47 22 = (75049, 6405477, 2275229) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 109 47 47 22 80 69 0 = 639436 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 109 47 47 22 69 0 639436 = 2390446 := by decide +kernel
private theorem hTR_o1 : triRankFastB 109 148 47 47 22 = 2390446 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 148 47 47 22 195 1 24 cML_o1 rIL_o1 598 40 202 0 0 = (770301, 3870018) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 148 47 47 22 195 1 24 cML_o1 rIL_o1 598 40 162 770301 3870018 = (3355249, 41124592) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 148 47 47 22 195 1 24 cML_o1 rIL_o1 598 40 122 3355249 41124592 = (5192917, 127057124) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 148 47 47 22 195 1 24 cML_o1 rIL_o1 598 40 82 5192917 127057124 = (6075347, 201770943) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 148 47 47 22 195 1 24 cML_o1 rIL_o1 598 40 42 6075347 201770943 = (6197764, 216046795) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 148 47 47 22 195 1 24 cML_o1 rIL_o1 598 40 2 6197764 216046795 = (6197764, 216046795) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 148 47 47 22 195 1 24 cML_o1 rIL_o1 598 2 0 6197764 216046795 = (6197764, 216046795) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 148 47 47 22 195 1 = (6197764, 216046795) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 47 + 195 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win4.lo win4.hi 1 (win4.ones 1) = true := by
  change rowCheck 1751 2100 1 ⟨109, 148, 47, 47, 22, 1, 14824⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win4.o2: S=118, D=160, w=52, t=52, u=23, g=2, A=7580
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 467, 489, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714, 717, 719]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693]
private theorem hMF_o2 : cFastB 52 52 23 212 52 52 = 720 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 720 = 26 := by decide +kernel
private theorem hML_o2 : buildCMid 52 52 23 212 (nmin (160 + 1) 52) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 720 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 160 52 52 23 = (97200, 8995380, 3246060) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 118 52 52 23 80 81 0 = 723204 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 118 52 52 23 80 1 723204 = 3342311 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 118 52 52 23 1 0 3342311 = 3342429 := by decide +kernel
private theorem hTR_o2 : triRankFastB 118 160 52 52 23 = 3342429 := by
  apply triRankFastB_of_chunk
  rw [show 160 + 1 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 160 52 52 23 212 2 26 cML_o2 rIL_o2 720 40 224 0 0 = (835751, 5031248) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 160 52 52 23 212 2 26 cML_o2 rIL_o2 720 40 184 835751 5031248 = (4111046, 51053268) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 160 52 52 23 212 2 26 cML_o2 rIL_o2 720 40 144 4111046 51053268 = (6682713, 164489696) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 160 52 52 23 212 2 26 cML_o2 rIL_o2 720 40 104 6682713 164489696 = (8105554, 282034962) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 160 52 52 23 212 2 26 cML_o2 rIL_o2 720 40 64 8105554 282034962 = (8469604, 324752284) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 160 52 52 23 212 2 26 cML_o2 rIL_o2 720 40 24 8469604 324752284 = (8471070, 324973106) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 160 52 52 23 212 2 26 cML_o2 rIL_o2 720 24 0 8471070 324973106 = (8471070, 324973106) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 160 52 52 23 212 2 = (8471070, 324973106) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 52 + 212 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win4.lo win4.hi 1 (win4.ones 2) = true := by
  change rowCheck 1751 2100 1 ⟨118, 160, 52, 52, 23, 2, 7580⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win4.o3: S=127, D=172, w=55, t=55, u=24, g=3, A=6788
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 524, 547, 569, 590, 610, 629, 647, 664, 680, 695, 709, 722, 734, 745, 755, 764, 772, 779, 785, 790, 794, 797, 799]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794]
private theorem hMF_o3 : cFastB 55 55 24 227 55 55 = 800 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 800 = 28 := by decide +kernel
private theorem hML_o3 : buildCMid 55 55 24 227 (nmin (172 + 1) 55) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 800 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 172 55 55 24 = (116400, 11556000, 4109700) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 127 55 55 24 80 93 0 = 742555 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 127 55 55 24 80 13 742555 = 4271179 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 127 55 55 24 13 0 4271179 = 4324869 := by decide +kernel
private theorem hTR_o3 : triRankFastB 127 172 55 55 24 = 4324869 := by
  apply triRankFastB_of_chunk
  rw [show 172 + 1 = 80 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 93 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 172 55 55 24 227 3 28 cML_o3 rIL_o3 800 40 242 0 0 = (901201, 6323378) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 172 55 55 24 227 3 28 cML_o3 rIL_o3 800 40 202 901201 6323378 = (4738280, 61769475) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 172 55 55 24 227 3 28 cML_o3 rIL_o3 800 40 162 4738280 61769475 = (7959953, 201779564) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 172 55 55 24 227 3 28 cML_o3 rIL_o3 800 40 122 7959953 201779564 = (9907793, 361968804) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 172 55 55 24 227 3 28 cML_o3 rIL_o3 800 40 82 9907793 361968804 = (10609602, 445320643) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 172 55 55 24 227 3 28 cML_o3 rIL_o3 800 40 42 10609602 445320643 = (10640502, 449966343) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 172 55 55 24 227 3 28 cML_o3 rIL_o3 800 40 2 10640502 449966343 = (10640502, 449966343) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 172 55 55 24 227 3 28 cML_o3 rIL_o3 800 2 0 10640502 449966343 = (10640502, 449966343) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 172 55 55 24 227 3 = (10640502, 449966343) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 55 + 227 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win4.lo win4.hi 1 (win4.ones 3) = true := by
  change rowCheck 1751 2100 1 ⟨127, 172, 55, 55, 24, 3, 6788⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win4.o4: S=133, D=181, w=58, t=58, u=26, g=4, A=6605
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870]
private theorem hMF_o4 : cFastB 58 58 26 239 58 58 = 891 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem hML_o4 : buildCMid 58 58 26 239 (nmin (181 + 1) 58) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 891 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 181 58 58 26 = (136323, 14246496, 5089500) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 133 58 58 26 80 102 0 = 766173 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 133 58 58 26 80 22 766173 = 5028292 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 133 58 58 26 22 0 5028292 = 5265606 := by decide +kernel
private theorem hTR_o4 : triRankFastB 133 181 58 58 26 = 5265606 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 181 58 58 26 239 4 29 cML_o4 rIL_o4 891 40 257 0 0 = (948801, 7604091) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 181 58 58 26 239 4 29 cML_o4 rIL_o4 891 40 217 948801 7604091 = (5306963, 72039212) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 181 58 58 26 239 4 29 cML_o4 rIL_o4 891 40 177 5306963 72039212 = (9201506, 237635579) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 181 58 58 26 239 4 29 cML_o4 rIL_o4 891 40 137 9201506 237635579 = (11681446, 439360979) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 181 58 58 26 239 4 29 cML_o4 rIL_o4 891 40 97 11681446 439360979 = (12748431, 566122680) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 181 58 58 26 239 4 29 cML_o4 rIL_o4 891 40 57 12748431 566122680 = (12853837, 582036315) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 181 58 58 26 239 4 29 cML_o4 rIL_o4 891 40 17 12853837 582036315 = (12853837, 582036315) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 181 58 58 26 239 4 29 cML_o4 rIL_o4 891 17 0 12853837 582036315 = (12853837, 582036315) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 181 58 58 26 239 4 = (12853837, 582036315) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 58 + 239 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win4.lo win4.hi 1 (win4.ones 4) = true := by
  change rowCheck 1751 2100 1 ⟨133, 181, 58, 58, 26, 4, 6605⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win4.o5: S=141, D=192, w=61, t=61, u=27, g=5, A=6396
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 629, 655, 680, 704, 727, 749, 770, 790, 809, 827, 844, 860, 875, 889, 902, 914, 925, 935, 944, 952, 959, 965, 970, 974, 977, 979]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979]
private theorem hMF_o5 : cFastB 61 61 27 253 61 61 = 980 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 980 = 31 := by decide +kernel
private theorem hML_o5 : buildCMid 61 61 27 253 (nmin (192 + 1) 61) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 980 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 192 61 61 27 = (159250, 17634610, 6249320) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 141 61 61 27 80 113 0 = 782640 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 141 61 61 27 80 33 782640 = 5761518 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 141 61 61 27 33 0 5761518 = 6523433 := by decide +kernel
private theorem hTR_o5 : triRankFastB 141 192 61 61 27 = 6523433 := by
  apply triRankFastB_of_chunk
  rw [show 192 + 1 = 80 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 113 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 192 61 61 27 253 5 31 cML_o5 rIL_o5 980 40 274 0 0 = (1008301, 9086782) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 192 61 61 27 253 5 31 cML_o5 rIL_o5 980 40 234 1008301 9086782 = (5936199, 84108055) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 192 61 61 27 253 5 31 cML_o5 rIL_o5 980 40 194 5936199 84108055 = (10631367, 279869389) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 192 61 61 27 253 5 31 cML_o5 rIL_o5 980 40 154 10631367 279869389 = (13776487, 533063869) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 192 61 61 27 253 5 31 cML_o5 rIL_o5 980 40 114 13776487 533063869 = (15355266, 720582240) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 192 61 61 27 253 5 31 cML_o5 rIL_o5 980 40 74 15355266 720582240 = (15644006, 764658960) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 192 61 61 27 253 5 31 cML_o5 rIL_o5 980 40 34 15644006 764658960 = (15644006, 764658960) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 192 61 61 27 253 5 31 cML_o5 rIL_o5 980 34 0 15644006 764658960 = (15644006, 764658960) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 192 61 61 27 253 5 = (15644006, 764658960) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 61 + 253 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win4.lo win4.hi 1 (win4.ones 5) = true := by
  change rowCheck 1751 2100 1 ⟨141, 192, 61, 61, 27, 5, 6396⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win4.o6: S=146, D=198, w=64, t=64, u=28, g=6, A=29022
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 695, 722, 748, 773, 797, 820, 842, 863, 883, 902, 920, 937, 953, 968, 982, 995, 1007, 1018, 1028, 1037, 1045, 1052, 1058, 1063, 1067, 1070, 1072]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059]
private theorem hMF_o6 : cFastB 64 64 28 262 64 64 = 1073 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1073 = 32 := by decide +kernel
private theorem hML_o6 : buildCMid 64 64 28 262 (nmin (198 + 1) 64) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1073 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 198 64 64 28 = (179191, 20508249, 7367334) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 146 64 64 28 80 119 0 = 861062 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 146 64 64 28 80 39 861062 = 6390138 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 146 64 64 28 39 0 6390138 = 7618000 := by decide +kernel
private theorem hTR_o6 : triRankFastB 146 198 64 64 28 = 7618000 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 198 64 64 28 262 6 32 cML_o6 rIL_o6 1073 40 286 0 0 = (1038051, 10391778) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 198 64 64 28 262 6 32 cML_o6 rIL_o6 1073 40 246 1038051 10391778 = (6368364, 94094572) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 198 64 64 28 262 6 32 cML_o6 rIL_o6 1073 40 206 6368364 94094572 = (11746162, 313472901) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 198 64 64 28 262 6 32 cML_o6 rIL_o6 1073 40 166 11746162 313472901 = (15435182, 606526341) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 198 64 64 28 262 6 32 cML_o6 rIL_o6 1073 40 126 15435182 606526341 = (17407658, 839359751) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 198 64 64 28 262 6 32 cML_o6 rIL_o6 1073 40 86 17407658 839359751 = (17871188, 910341710) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 198 64 64 28 262 6 32 cML_o6 rIL_o6 1073 40 46 17871188 910341710 = (17872626, 910612887) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 198 64 64 28 262 6 32 cML_o6 rIL_o6 1073 40 6 17872626 910612887 = (17872626, 910612887) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 198 64 64 28 262 6 32 cML_o6 rIL_o6 1073 6 0 17872626 910612887 = (17872626, 910612887) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 198 64 64 28 262 6 = (17872626, 910612887) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 64 + 262 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win4.lo win4.hi 1 (win4.ones 6) = true := by
  change rowCheck 1751 2100 1 ⟨146, 198, 64, 64, 28, 6, 29022⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win4.o7: S=154, D=209, w=67, t=67, u=30, g=7, A=7481
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 743, 772, 800, 827, 853, 878, 902, 925, 947, 968, 988, 1007, 1025, 1042, 1058, 1073, 1087, 1100, 1112, 1123, 1133, 1142, 1150, 1157, 1163, 1168, 1172, 1175, 1177]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176]
private theorem hMF_o7 : cFastB 67 67 30 276 67 67 = 1178 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1178 = 34 := by decide +kernel
private theorem hML_o7 : buildCMid 67 67 30 276 (nmin (209 + 1) 67) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1178 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 209 67 67 30 = (207917, 25091989, 8972640) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 154 67 67 30 80 130 0 = 882395 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 154 67 67 30 80 50 882395 = 6917924 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 154 67 67 30 50 0 6917924 = 9324293 := by decide +kernel
private theorem hTR_o7 : triRankFastB 154 209 67 67 30 = 9324293 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 209 67 67 30 276 7 34 cML_o7 rIL_o7 1178 40 303 0 0 = (1097551, 12082719) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 209 67 67 30 276 7 34 cML_o7 rIL_o7 1178 40 263 1097551 12082719 = (7015909, 107800885) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 209 67 67 30 276 7 34 cML_o7 rIL_o7 1178 40 223 7015909 107800885 = (13422466, 362597412) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 209 67 67 30 276 7 34 cML_o7 rIL_o7 1178 40 183 13422466 362597412 = (17986426, 719666112) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 209 67 67 30 276 7 34 cML_o7 rIL_o7 1178 40 143 17986426 719666112 = (20665586, 1033792412) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 209 67 67 30 276 7 34 cML_o7 rIL_o7 1178 40 103 20665586 1033792412 = (21554307, 1170512138) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 209 67 67 30 276 7 34 cML_o7 rIL_o7 1178 40 63 21554307 1170512138 = (21586848, 1176594306) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 209 67 67 30 276 7 34 cML_o7 rIL_o7 1178 40 23 21586848 1176594306 = (21586848, 1176594306) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 209 67 67 30 276 7 34 cML_o7 rIL_o7 1178 23 0 21586848 1176594306 = (21586848, 1176594306) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 209 67 67 30 276 7 = (21586848, 1176594306) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 67 + 276 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win4.lo win4.hi 1 (win4.ones 7) = true := by
  change rowCheck 1751 2100 1 ⟨154, 209, 67, 67, 30, 7, 7481⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win4.o8: S=158, D=215, w=69, t=69, u=31, g=8, A=31317
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 752, 783, 813, 842, 870, 897, 923, 948, 972, 995, 1017, 1038, 1058, 1077, 1095, 1112, 1128, 1143, 1157, 1170, 1182, 1193, 1203, 1212, 1220, 1227, 1233, 1238, 1242, 1245, 1247]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224]
private theorem hMF_o8 : cFastB 69 69 31 284 69 69 = 1248 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1248 = 35 := by decide +kernel
private theorem hML_o8 : buildCMid 69 69 31 284 (nmin (215 + 1) 69) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1248 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 215 69 69 31 = (226512, 28125136, 10070864) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 158 69 69 31 80 136 0 = 893851 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 158 69 69 31 80 56 893851 = 7164686 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 158 69 69 31 56 0 7164686 = 10380691 := by decide +kernel
private theorem hTR_o8 : triRankFastB 158 215 69 69 31 = 10380691 := by
  apply triRankFastB_of_chunk
  rw [show 215 + 1 = 80 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 136 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 215 69 69 31 284 8 35 cML_o8 rIL_o8 1248 40 313 0 0 = (1127301, 13536465) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 215 69 69 31 284 8 35 cML_o8 rIL_o8 1248 40 273 1127301 13536465 = (7360185, 118846918) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 215 69 69 31 284 8 35 cML_o8 rIL_o8 1248 40 233 7360185 118846918 = (14404731, 398482549) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 215 69 69 31 284 8 35 cML_o8 rIL_o8 1248 40 193 14404731 398482549 = (19503051, 796526229) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 215 69 69 31 284 8 35 cML_o8 rIL_o8 1248 40 153 19503051 796526229 = (22604571, 1160144309) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 215 69 69 31 284 8 35 cML_o8 rIL_o8 1248 40 113 22604571 1160144309 = (23768461, 1339859587) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 215 69 69 31 284 8 35 cML_o8 rIL_o8 1248 40 73 23768461 1339859587 = (23843109, 1353855995) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 215 69 69 31 284 8 35 cML_o8 rIL_o8 1248 40 33 23843109 1353855995 = (23843109, 1353855995) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 215 69 69 31 284 8 35 cML_o8 rIL_o8 1248 33 0 23843109 1353855995 = (23843109, 1353855995) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 215 69 69 31 284 8 = (23843109, 1353855995) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 69 + 284 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win4.lo win4.hi 1 (win4.ones 8) = true := by
  change rowCheck 1751 2100 1 ⟨158, 215, 69, 69, 31, 8, 31317⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win4.o9: S=159, D=220, w=74, t=74, u=32, g=1, A=797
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
private theorem row_o9_ok : rowCheck win4.lo win4.hi 1 (win4.ones 9) = true := by
  change rowCheck 1751 2100 1 ⟨159, 220, 74, 74, 32, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win4.h0: S=51, D=69, w=21, t=21, u=10, g=1, A=83
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 87, 96, 104, 111, 117, 122, 126, 129, 131]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem hMF_h0 : cFastB 21 21 10 90 21 21 = 132 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 132 = 11 := by decide +kernel
private theorem hML_h0 : buildCMid 21 21 10 90 (nmin (69 + 1) 21) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 132 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 69 21 21 10 = (7854, 310750, 105754) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 51 21 21 10 70 0 0 = 119588 := by decide +kernel
private theorem hTR_h0 : triRankFastB 51 69 21 21 10 = 119588 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 69 21 21 10 90 1 11 cML_h0 rIL_h0 132 40 71 0 0 = (179300, 1419238) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 69 21 21 10 90 1 11 cML_h0 rIL_h0 132 40 31 179300 1419238 = (289981, 4999785) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 69 21 21 10 90 1 11 cML_h0 rIL_h0 132 31 0 289981 4999785 = (290967, 5059888) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 69 21 21 10 90 1 = (290967, 5059888) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 21 + 90 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win4.lo win4.hi 2 (win4.h0) = true := by
  change rowCheck 1751 2100 2 ⟨51, 69, 21, 21, 10, 1, 83⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win4.h1: S=122, D=165, w=53, t=53, u=25, g=18, A=170
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751, 753]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747]
private theorem hMF_h1 : cFastB 53 53 25 218 53 53 = 754 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 754 = 27 := by decide +kernel
private theorem hML_h1 : buildCMid 53 53 25 218 (nmin (165 + 1) 53) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 18 754 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 165 53 53 25 = (105183, 10023676, 3598907) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 122 53 53 25 80 86 0 = 737522 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 122 53 53 25 80 6 737522 = 3752266 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 122 53 53 25 6 0 3752266 = 3758888 := by decide +kernel
private theorem hTR_h1 : triRankFastB 122 165 53 53 25 = 3758888 := by
  apply triRankFastB_of_chunk
  rw [show 165 + 1 = 80 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 86 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 165 53 53 25 218 18 27 cML_h1 rIL_h1 754 40 231 0 0 = (770301, 16965135) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 165 53 53 25 218 18 27 cML_h1 rIL_h1 754 40 191 770301 16965135 = (3745623, 115563900) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 165 53 53 25 218 18 27 cML_h1 rIL_h1 754 40 151 3745623 115563900 = (5820143, 259149560) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 165 53 53 25 218 18 27 cML_h1 rIL_h1 754 40 111 5820143 259149560 = (6690048, 352361446) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 165 53 53 25 218 18 27 cML_h1 rIL_h1 754 40 71 6690048 352361446 = (6742230, 359665613) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 165 53 53 25 218 18 27 cML_h1 rIL_h1 754 40 31 6742230 359665613 = (6742230, 359665613) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 165 53 53 25 218 18 27 cML_h1 rIL_h1 754 31 0 6742230 359665613 = (6742230, 359665613) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 165 53 53 25 218 18 = (6742230, 359665613) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 53 + 218 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win4.lo win4.hi 2 (win4.h1) = true := by
  change rowCheck 1751 2100 2 ⟨122, 165, 53, 53, 25, 18, 170⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win4_ok : windowCheck win4 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
