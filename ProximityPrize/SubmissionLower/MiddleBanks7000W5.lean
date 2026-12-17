import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win5.o0: S=88, D=120, w=37, t=36, u=16, g=0, A=19979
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
private theorem row_o0_ok : rowCheck win5.lo win5.hi 1 (win5.ones 0) = true := by
  change rowCheck 3151 3300 1 ⟨88, 120, 37, 36, 16, 0, 19979⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win5.o1: S=99, D=135, w=42, t=41, u=18, g=1, A=119181
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 322, 339, 355, 370, 384, 397, 409, 420, 430, 439, 447, 454, 460, 465, 469, 472]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459]
private theorem hMF_o1 : cFastB 42 41 18 177 41 42 = 474 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 474 = 21 := by decide +kernel
private theorem hML_o1 : buildCMid 42 41 18 177 (nmin (135 + 1) 41) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 474 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 135 42 41 18 = (54531, 4232956, 1464752) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 99 42 41 18 80 56 0 = 543471 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 99 42 41 18 56 0 543471 = 1576364 := by decide +kernel
private theorem hTR_o1 : triRankFastB 99 135 42 41 18 = 1576364 := by
  apply triRankFastB_of_chunk
  rw [show 135 + 1 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 135 42 41 18 177 1 21 cML_o1 rIL_o1 474 40 179 0 0 = (692601, 3485304) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 135 42 41 18 177 1 21 cML_o1 rIL_o1 474 40 139 692601 3485304 = (2529783, 35054497) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 135 42 41 18 177 1 21 cML_o1 rIL_o1 474 40 99 2529783 35054497 = (3673103, 94916917) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 135 42 41 18 177 1 21 cML_o1 rIL_o1 474 40 59 3673103 94916917 = (4071634, 130180902) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 135 42 41 18 177 1 21 cML_o1 rIL_o1 474 40 19 4071634 130180902 = (4082183, 131435202) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 135 42 41 18 177 1 21 cML_o1 rIL_o1 474 19 0 4082183 131435202 = (4082183, 131435202) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 135 42 41 18 177 1 = (4082183, 131435202) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 42 + 177 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win5.lo win5.hi 1 (win5.ones 1) = true := by
  change rowCheck 3151 3300 1 ⟨99, 135, 42, 41, 18, 1, 119181⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win5.o2: S=110, D=149, w=47, t=47, u=20, g=2, A=25345
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567]
private theorem hMF_o2 : cFastB 47 47 20 196 47 47 = 588 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 588 = 24 := by decide +kernel
private theorem hML_o2 : buildCMid 47 47 20 196 (nmin (149 + 1) 47) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 588 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 149 47 47 20 = (74382, 6385484, 2237060) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 110 47 47 20 80 70 0 = 628793 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 110 47 47 20 70 0 628793 = 2401875 := by decide +kernel
private theorem hTR_o2 : triRankFastB 110 149 47 47 20 = 2401875 := by
  apply triRankFastB_of_chunk
  rw [show 149 + 1 = 80 + 70 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 149 47 47 20 196 2 24 cML_o2 rIL_o2 588 40 203 0 0 = (770301, 4640319) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 149 47 47 20 196 2 24 cML_o2 rIL_o2 588 40 163 770301 4640319 = (3297383, 45506904) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 149 47 47 20 196 2 24 cML_o2 rIL_o2 588 40 123 3297383 45506904 = (5061720, 132983824) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 149 47 47 20 196 2 24 cML_o2 rIL_o2 588 40 83 5061720 132983824 = (5886730, 205108432) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 149 47 47 20 196 2 24 cML_o2 rIL_o2 588 40 43 5886730 205108432 = (5987575, 217128291) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 149 47 47 20 196 2 24 cML_o2 rIL_o2 588 40 3 5987575 217128291 = (5987575, 217128291) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 149 47 47 20 196 2 24 cML_o2 rIL_o2 588 3 0 5987575 217128291 = (5987575, 217128291) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 149 47 47 20 196 2 = (5987575, 217128291) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 47 + 196 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win5.lo win5.hi 1 (win5.ones 2) = true := by
  change rowCheck 3151 3300 1 ⟨110, 149, 47, 47, 20, 2, 25345⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win5.o3: S=120, D=163, w=51, t=50, u=22, g=3, A=688189
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 459, 480, 500, 519, 537, 554, 570, 585, 599, 612, 624, 635, 645, 654, 662, 669, 675, 680, 684, 687]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684]
private theorem hMF_o3 : cFastB 51 50 22 214 50 51 = 689 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 689 = 26 := by decide +kernel
private theorem hML_o3 : buildCMid 51 50 22 214 (nmin (163 + 1) 50) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 689 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 163 51 50 22 = (95452, 8953884, 3119983) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 120 51 50 22 80 84 0 = 658637 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 120 51 50 22 80 4 658637 = 3350563 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 120 51 50 22 4 0 3350563 = 3352918 := by decide +kernel
private theorem hTR_o3 : triRankFastB 120 163 51 50 22 = 3352918 := by
  apply triRankFastB_of_chunk
  rw [show 163 + 1 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 163 51 50 22 214 3 26 cML_o3 rIL_o3 689 40 225 0 0 = (847651, 5949977) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 163 51 50 22 214 3 26 cML_o3 rIL_o3 689 40 185 847651 5949977 = (4053514, 56933947) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 163 51 50 22 214 3 26 cML_o3 rIL_o3 689 40 145 4053514 56933947 = (6511760, 174337199) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 163 51 50 22 214 3 26 cML_o3 rIL_o3 689 40 105 6511760 174337199 = (7868700, 291572619) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 163 51 50 22 214 3 26 cML_o3 rIL_o3 689 40 65 7868700 291572619 = (8209425, 332821379) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 163 51 50 22 214 3 26 cML_o3 rIL_o3 689 40 25 8209425 332821379 = (8210429, 332976619) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 163 51 50 22 214 3 26 cML_o3 rIL_o3 689 25 0 8210429 332976619 = (8210429, 332976619) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 163 51 50 22 214 3 = (8210429, 332976619) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 51 + 214 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6
private theorem row_o3_ok : rowCheck win5.lo win5.hi 1 (win5.ones 3) = true := by
  change rowCheck 3151 3300 1 ⟨120, 163, 51, 50, 22, 3, 688189⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win5.o4: S=130, D=177, w=55, t=54, u=24, g=4, A=220991
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 524, 547, 569, 590, 610, 629, 647, 664, 680, 695, 709, 722, 734, 745, 755, 764, 772, 779, 785, 790, 794, 797]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782]
private theorem hMF_o4 : cFastB 55 54 24 232 54 55 = 799 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 799 = 28 := by decide +kernel
private theorem hML_o4 : buildCMid 55 54 24 232 (nmin (177 + 1) 54) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 799 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 177 55 54 24 = (120277, 12241732, 4247935) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 130 55 54 24 80 98 0 = 686333 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 130 55 54 24 80 18 686333 = 4431296 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 130 55 54 24 18 0 4431296 = 4564961 := by decide +kernel
private theorem hTR_o4 : triRankFastB 130 177 55 54 24 = 4564961 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 177 55 54 24 232 4 28 cML_o4 rIL_o4 799 40 247 0 0 = (925001, 7414335) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 177 55 54 24 232 4 28 cML_o4 rIL_o4 799 40 207 925001 7414335 = (4865596, 69536621) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 177 55 54 24 232 4 28 cML_o4 rIL_o4 799 40 167 4865596 69536621 = (8171461, 220870762) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 177 55 54 24 232 4 28 cML_o4 rIL_o4 799 40 127 8171461 220870762 = (10202841, 393012002) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 177 55 54 24 232 4 28 cML_o4 rIL_o4 799 40 87 10202841 393012002 = (10978410, 487324943) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 177 55 54 24 232 4 28 cML_o4 rIL_o4 799 40 47 10978410 487324943 = (11022157, 494028717) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 177 55 54 24 232 4 28 cML_o4 rIL_o4 799 40 7 11022157 494028717 = (11022157, 494028717) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 177 55 54 24 232 4 28 cML_o4 rIL_o4 799 7 0 11022157 494028717 = (11022157, 494028717) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 177 55 54 24 232 4 = (11022157, 494028717) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 55 + 232 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win5.lo win5.hi 1 (win5.ones 4) = true := by
  change rowCheck 3151 3300 1 ⟨130, 177, 55, 54, 24, 4, 220991⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win5.o5: S=140, D=190, w=60, t=58, u=26, g=5, A=78157
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 620, 645, 669, 692, 714, 735, 755, 774, 792, 809, 825, 840, 854, 867, 879, 890, 900, 909, 917, 924, 930, 935, 939]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916]
private theorem hMF_o5 : cFastB 60 58 26 250 58 60 = 942 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 942 = 30 := by decide +kernel
private theorem hML_o5 : buildCMid 60 58 26 250 (nmin (190 + 1) 58) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 942 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 190 60 58 26 = (151750, 16609847, 5837511) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 140 60 58 26 80 111 0 = 769307 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 140 60 58 26 80 31 769307 = 5572250 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 140 60 58 26 31 0 5572250 = 6211115 := by decide +kernel
private theorem hTR_o5 : triRankFastB 140 190 60 58 26 = 6211115 := by
  apply triRankFastB_of_chunk
  rw [show 190 + 1 = 80 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 111 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 190 60 58 26 250 5 30 cML_o5 rIL_o5 942 40 270 0 0 = (996401, 8980004) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 190 60 58 26 250 5 30 cML_o5 rIL_o5 942 40 230 996401 8980004 = (5748258, 82835216) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 190 60 58 26 250 5 30 cML_o5 rIL_o5 942 40 190 5748258 82835216 = (10161406, 272102232) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 190 60 58 26 250 5 30 cML_o5 rIL_o5 942 40 150 10161406 272102232 = (13080086, 510894992) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 190 60 58 26 250 5 30 cML_o5 rIL_o5 942 40 110 13080086 510894992 = (14494400, 680498223) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 190 60 58 26 250 5 30 cML_o5 rIL_o5 942 40 70 14494400 680498223 = (14717702, 714722459) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 190 60 58 26 250 5 30 cML_o5 rIL_o5 942 40 30 14717702 714722459 = (14717702, 714722459) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 190 60 58 26 250 5 30 cML_o5 rIL_o5 942 30 0 14717702 714722459 = (14717702, 714722459) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 190 60 58 26 250 5 = (14717702, 714722459) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 60 + 250 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win5.lo win5.hi 1 (win5.ones 5) = true := by
  change rowCheck 3151 3300 1 ⟨140, 190, 60, 58, 26, 5, 78157⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win5.o6: S=152, D=207, w=64, t=62, u=27, g=6, A=427850
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 686, 713, 739, 764, 788, 811, 833, 854, 874, 893, 911, 928, 944, 959, 973, 986, 998, 1009, 1019, 1028, 1036, 1043, 1049, 1054, 1058]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059]
private theorem hMF_o6 : cFastB 64 62 27 271 62 64 = 1061 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1061 = 32 := by decide +kernel
private theorem hML_o6 : buildCMid 64 62 27 271 (nmin (207 + 1) 62) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1061 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 207 64 62 27 = (186830, 22220700, 7652405) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 152 64 62 27 80 128 0 = 756856 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 152 64 62 27 80 48 756856 = 6194850 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 152 64 62 27 48 0 6194850 = 8290540 := by decide +kernel
private theorem hTR_o6 : triRankFastB 152 207 64 62 27 = 8290540 := by
  apply triRankFastB_of_chunk
  rw [show 207 + 1 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 207 64 62 27 271 6 32 cML_o6 rIL_o6 1061 40 295 0 0 = (1091601, 10925829) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 207 64 62 27 271 6 32 cML_o6 rIL_o6 1061 40 255 1091601 10925829 = (6694660, 99415003) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 207 64 62 27 271 6 32 cML_o6 rIL_o6 1061 40 215 6694660 99415003 = (12386139, 333517215) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 207 64 62 27 271 6 32 cML_o6 rIL_o6 1061 40 175 12386139 333517215 = (16405999, 654784355) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 207 64 62 27 271 6 32 cML_o6 rIL_o6 1061 40 135 16405999 654784355 = (18728259, 930808295) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 207 64 62 27 271 6 32 cML_o6 rIL_o6 1061 40 95 18728259 930808295 = (19451133, 1042924529) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 207 64 62 27 271 6 32 cML_o6 rIL_o6 1061 40 55 19451133 1042924529 = (19469069, 1046299578) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 207 64 62 27 271 6 32 cML_o6 rIL_o6 1061 40 15 19469069 1046299578 = (19469069, 1046299578) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 207 64 62 27 271 6 32 cML_o6 rIL_o6 1061 15 0 19469069 1046299578 = (19469069, 1046299578) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 207 64 62 27 271 6 = (19469069, 1046299578) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 64 + 271 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win5.lo win5.hi 1 (win5.ones 6) = true := by
  change rowCheck 3151 3300 1 ⟨152, 207, 64, 62, 27, 6, 427850⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win5.o7: S=158, D=215, w=68, t=67, u=29, g=7, A=51639
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 794, 822, 849, 875, 900, 924, 947, 969, 990, 1010, 1029, 1047, 1064, 1080, 1095, 1109, 1122, 1134, 1145, 1155, 1164, 1172, 1179, 1185, 1190, 1194, 1197]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176]
private theorem hMF_o7 : cFastB 68 67 29 283 67 68 = 1199 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1199 = 34 := by decide +kernel
private theorem hML_o7 : buildCMid 68 67 29 283 (nmin (215 + 1) 67) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1199 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 215 68 67 29 = (218252, 27044958, 9514446) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 158 68 67 29 80 136 0 = 844336 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 158 68 67 29 80 56 844336 = 6873835 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 158 68 67 29 56 0 6873835 = 10031262 := by decide +kernel
private theorem hTR_o7 : triRankFastB 158 215 68 67 29 = 10031262 := by
  apply triRankFastB_of_chunk
  rw [show 215 + 1 = 80 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 136 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 215 68 67 29 283 7 34 cML_o7 rIL_o7 1199 40 311 0 0 = (1133251, 12474453) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 215 68 67 29 283 7 34 cML_o7 rIL_o7 1199 40 271 1133251 12474453 = (7301032, 111691358) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 215 68 67 29 283 7 34 cML_o7 rIL_o7 1199 40 231 7301032 111691358 = (14120884, 378596965) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 215 68 67 29 283 7 34 cML_o7 rIL_o7 1199 40 191 14120884 378596965 = (19072144, 762246625) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 215 68 67 29 283 7 34 cML_o7 rIL_o7 1199 40 151 19072144 762246625 = (22105004, 1116057885) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 215 68 67 29 283 7 34 cML_o7 rIL_o7 1199 40 111 22105004 1116057885 = (23270050, 1295337397) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 215 68 67 29 283 7 34 cML_o7 rIL_o7 1199 40 71 23270050 1295337397 = (23351664, 1310588351) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 215 68 67 29 283 7 34 cML_o7 rIL_o7 1199 40 31 23351664 1310588351 = (23351664, 1310588351) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 215 68 67 29 283 7 34 cML_o7 rIL_o7 1199 31 0 23351664 1310588351 = (23351664, 1310588351) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 215 68 67 29 283 7 = (23351664, 1310588351) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 68 + 283 = 40 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 311 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win5.lo win5.hi 1 (win5.ones 7) = true := by
  change rowCheck 3151 3300 1 ⟨158, 215, 68, 67, 29, 7, 51639⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win5.o8: S=165, D=224, w=71, t=71, u=34, g=8, A=32683
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 769, 802, 834, 865, 895, 924, 952, 979, 1005, 1030, 1054, 1077, 1099, 1120, 1140, 1159, 1177, 1194, 1210, 1225, 1239, 1252, 1264, 1275, 1285, 1294, 1302, 1309, 1315, 1320, 1324, 1327, 1329]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298]
private theorem hMF_o8 : cFastB 71 71 34 295 71 71 = 1330 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1330 = 36 := by decide +kernel
private theorem hML_o8 : buildCMid 71 71 34 295 (nmin (224 + 1) 71) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1330 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 224 71 71 34 = (252035, 32553745, 11583215) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 165 71 71 34 80 145 0 = 912162 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 165 71 71 34 80 65 912162 = 7448080 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 165 71 71 34 65 0 7448080 = 12123240 := by decide +kernel
private theorem hTR_o8 : triRankFastB 165 224 71 71 34 = 12123240 := by
  apply triRankFastB_of_chunk
  rw [show 224 + 1 = 80 + 145 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 145 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 224 71 71 34 295 8 36 cML_o8 rIL_o8 1330 40 326 0 0 = (1180851, 14177616) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 224 71 71 34 295 8 36 cML_o8 rIL_o8 1330 40 286 1180851 14177616 = (7889596, 125224039) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 224 71 71 34 295 8 36 cML_o8 rIL_o8 1330 40 246 7889596 125224039 = (15929558, 428953243) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 224 71 71 34 295 8 36 cML_o8 rIL_o8 1330 40 206 15929558 428953243 = (21915798, 882537823) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 224 71 71 34 295 8 36 cML_o8 rIL_o8 1330 40 166 21915798 882537823 = (25774038, 1326645603) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 224 71 71 34 295 8 36 cML_o8 rIL_o8 1330 40 126 25774038 1326645603 = (27522634, 1594219787) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 224 71 71 34 295 8 36 cML_o8 rIL_o8 1330 40 86 27522634 1594219787 = (27759223, 1638417124) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 224 71 71 34 295 8 36 cML_o8 rIL_o8 1330 40 46 27759223 1638417124 = (27759223, 1638417124) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 224 71 71 34 295 8 36 cML_o8 rIL_o8 1330 40 6 27759223 1638417124 = (27759223, 1638417124) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 224 71 71 34 295 8 36 cML_o8 rIL_o8 1330 6 0 27759223 1638417124 = (27759223, 1638417124) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 224 71 71 34 295 8 = (27759223, 1638417124) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 71 + 295 = 40 + 326 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 326 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win5.lo win5.hi 1 (win5.ones 8) = true := by
  change rowCheck 3151 3300 1 ⟨165, 224, 71, 71, 34, 8, 32683⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win5.h0: S=33, D=45, w=13, t=13, u=5, g=1, A=72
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
  change rowCheck 3151 3300 2 ⟨33, 45, 13, 13, 5, 1, 72⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win5.h1: S=95, D=129, w=41, t=41, u=17, g=12, A=129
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
  change rowCheck 3151 3300 2 ⟨95, 129, 41, 41, 17, 12, 129⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win5_ok : windowCheck win5 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
