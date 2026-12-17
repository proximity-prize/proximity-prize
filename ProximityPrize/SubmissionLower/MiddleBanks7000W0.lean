import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win0.o0: S=101, D=137, w=43, t=42, u=19, g=0, A=18433
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 329, 347, 364, 380, 395, 409, 422, 434, 445, 455, 464, 472, 479, 485, 490, 494, 497]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484]
private theorem hMF_o0 : cFastB 43 42 19 180 42 43 = 499 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 499 = 22 := by decide +kernel
private theorem hML_o0 : buildCMid 43 42 19 180 (nmin (137 + 1) 42) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 499 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 137 43 42 19 = (58155, 4586450, 1604095) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 101 43 42 19 80 58 0 = 576707 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 101 43 42 19 58 0 576707 = 1724192 := by decide +kernel
private theorem hTR_o0 : triRankFastB 101 137 43 42 19 = 1724192 := by
  apply triRankFastB_of_chunk
  rw [show 137 + 1 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 137 43 42 19 180 0 22 cML_o0 rIL_o0 499 40 183 0 0 = (710801, 2863327) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 137 43 42 19 180 0 22 cML_o0 rIL_o0 499 40 143 710801 2863327 = (2721512, 32525695) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 137 43 42 19 180 0 22 cML_o0 rIL_o0 499 40 103 2721512 32525695 = (4034781, 96248691) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 137 43 42 19 180 0 22 cML_o0 rIL_o0 499 40 63 4034781 96248691 = (4556545, 140798570) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 137 43 42 19 180 0 22 cML_o0 rIL_o0 499 40 23 4556545 140798570 = (4585655, 144168752) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 137 43 42 19 180 0 22 cML_o0 rIL_o0 499 23 0 4585655 144168752 = (4585655, 144168752) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 137 43 42 19 180 0 = (4585655, 144168752) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 43 + 180 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win0.lo win0.hi 1 (win0.ones 0) = true := by
  change rowCheck 701 975 1 ⟨101, 137, 43, 42, 19, 0, 18433⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win0.o1: S=106, D=144, w=45, t=44, u=20, g=1, A=26355
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526]
private theorem hMF_o1 : cFastB 45 44 20 189 44 45 = 545 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 545 = 23 := by decide +kernel
private theorem hML_o1 : buildCMid 45 44 20 189 (nmin (144 + 1) 44) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 545 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 144 45 44 20 = (66785, 5533360, 1929880) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 106 45 44 20 80 65 0 = 593978 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 106 45 44 20 65 0 593978 = 2074438 := by decide +kernel
private theorem hTR_o1 : triRankFastB 106 144 45 44 20 = 2074438 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 144 45 44 20 189 1 23 cML_o1 rIL_o1 545 40 194 0 0 = (746501, 3751662) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 144 45 44 20 189 1 23 cML_o1 rIL_o1 545 40 154 746501 3751662 = (3041027, 39199317) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 144 45 44 20 189 1 23 cML_o1 rIL_o1 545 40 114 3041027 39199317 = (4597049, 115629254) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 144 45 44 20 189 1 23 cML_o1 rIL_o1 545 40 74 4597049 115629254 = (5283989, 175119112) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 144 45 44 20 189 1 23 cML_o1 rIL_o1 545 40 34 5283989 175119112 = (5348469, 182704372) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 144 45 44 20 189 1 23 cML_o1 rIL_o1 545 34 0 5348469 182704372 = (5348469, 182704372) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 144 45 44 20 189 1 = (5348469, 182704372) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 45 + 189 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win0.lo win0.hi 1 (win0.ones 1) = true := by
  change rowCheck 701 975 1 ⟨106, 144, 45, 44, 20, 1, 26355⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win0.o2: S=109, D=148, w=47, t=47, u=21, g=2, A=59110
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591, 593]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591]
private theorem hMF_o2 : cFastB 47 47 21 195 47 47 = 594 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 594 = 24 := by decide +kernel
private theorem hML_o2 : buildCMid 47 47 21 195 (nmin (148 + 1) 47) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 594 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 148 47 47 21 = (74547, 6362433, 2252393) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 109 47 47 21 80 69 0 = 635134 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 109 47 47 21 69 0 635134 = 2374630 := by decide +kernel
private theorem hTR_o2 : triRankFastB 109 148 47 47 21 = 2374630 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 148 47 47 21 195 2 24 cML_o2 rIL_o2 594 40 202 0 0 = (764351, 4604780) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 148 47 47 21 195 2 24 cML_o2 rIL_o2 594 40 162 764351 4604780 = (3294374, 45211907) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 148 47 47 21 195 2 24 cML_o2 rIL_o2 594 40 122 3294374 45211907 = (5056769, 132243516) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 148 47 47 21 195 2 24 cML_o2 rIL_o2 594 40 82 5056769 132243516 = (5870655, 203163330) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 148 47 47 21 195 2 24 cML_o2 rIL_o2 594 40 42 5870655 203163330 = (5965265, 214398182) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 148 47 47 21 195 2 24 cML_o2 rIL_o2 594 40 2 5965265 214398182 = (5965265, 214398182) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 148 47 47 21 195 2 24 cML_o2 rIL_o2 594 2 0 5965265 214398182 = (5965265, 214398182) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 148 47 47 21 195 2 = (5965265, 214398182) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 47 + 195 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win0.lo win0.hi 1 (win0.ones 2) = true := by
  change rowCheck 701 975 1 ⟨109, 148, 47, 47, 21, 2, 59110⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win0.o3: S=116, D=157, w=50, t=50, u=21, g=3, A=15941
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 450, 470, 489, 507, 524, 540, 555, 569, 582, 594, 605, 615, 624, 632, 639, 645, 650, 654, 657, 659]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658]
private theorem hMF_o3 : cFastB 50 50 21 207 50 50 = 660 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 660 = 25 := by decide +kernel
private theorem hML_o3 : buildCMid 50 50 21 207 (nmin (157 + 1) 50) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 660 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 157 50 50 21 = (87780, 7949975, 2804637) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 116 50 50 21 80 78 0 = 674125 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 116 50 50 21 78 0 674125 = 2986275 := by decide +kernel
private theorem hTR_o3 : triRankFastB 116 157 50 50 21 = 2986275 := by
  apply triRankFastB_of_chunk
  rw [show 157 + 1 = 80 + 78 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  exact hTR_o3_1
private theorem hPK_o3_0 : pluckerChunk 157 50 50 21 207 3 25 cML_o3 rIL_o3 660 40 217 0 0 = (811951, 5701043) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 157 50 50 21 207 3 25 cML_o3 rIL_o3 660 40 177 811951 5701043 = (3756243, 53876432) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 157 50 50 21 207 3 25 cML_o3 rIL_o3 660 40 137 3756243 53876432 = (5933963, 160176741) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 157 50 50 21 207 3 25 cML_o3 rIL_o3 660 40 97 5933963 160176741 = (7056403, 258015340) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 157 50 50 21 207 3 25 cML_o3 rIL_o3 660 40 57 7056403 258015340 = (7266773, 283362467) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 157 50 50 21 207 3 25 cML_o3 rIL_o3 660 40 17 7266773 283362467 = (7266773, 283362467) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 157 50 50 21 207 3 25 cML_o3 rIL_o3 660 17 0 7266773 283362467 = (7266773, 283362467) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 157 50 50 21 207 3 = (7266773, 283362467) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 50 + 207 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6
private theorem row_o3_ok : rowCheck win0.lo win0.hi 1 (win0.ones 3) = true := by
  change rowCheck 701 975 1 ⟨116, 157, 50, 50, 21, 3, 15941⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win0.o4: S=122, D=166, w=52, t=49, u=23, g=4, A=35439
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 467, 489, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699]
private theorem hMF_o4 : cFastB 52 49 23 218 49 52 = 714 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 714 = 26 := by decide +kernel
private theorem hML_o4 : buildCMid 52 49 23 218 (nmin (166 + 1) 49) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 714 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 166 52 49 23 = (100822, 9626085, 3358431) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 122 52 49 23 80 87 0 = 662385 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 122 52 49 23 80 7 662385 = 3585350 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 122 52 49 23 7 0 3585350 = 3595220 := by decide +kernel
private theorem hTR_o4 : triRankFastB 122 166 52 49 23 = 3595220 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 166 52 49 23 218 4 26 cML_o4 rIL_o4 714 40 230 0 0 = (859551, 6892506) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 166 52 49 23 218 4 26 cML_o4 rIL_o4 714 40 190 859551 6892506 = (4199791, 63379469) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 166 52 49 23 218 4 26 cML_o4 rIL_o4 714 40 150 4199791 63379469 = (6786403, 190353516) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 166 52 49 23 218 4 26 cML_o4 rIL_o4 714 40 110 6786403 190353516 = (8231323, 317239116) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 166 52 49 23 218 4 26 cML_o4 rIL_o4 714 40 70 8231323 317239116 = (8611804, 363942006) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 166 52 49 23 218 4 26 cML_o4 rIL_o4 714 40 30 8611804 363942006 = (8613690, 364236117) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 166 52 49 23 218 4 26 cML_o4 rIL_o4 714 30 0 8613690 364236117 = (8613690, 364236117) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 166 52 49 23 218 4 = (8613690, 364236117) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 52 + 218 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  exact hPK_o4_6
private theorem row_o4_ok : rowCheck win0.lo win0.hi 1 (win0.ones 4) = true := by
  change rowCheck 701 975 1 ⟨122, 166, 52, 49, 23, 4, 35439⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win0.o5: S=124, D=169, w=55, t=52, u=24, g=5, A=96616
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 524, 547, 569, 590, 610, 629, 647, 664, 680, 695, 709, 722, 734, 745, 755, 764, 772, 779, 785, 790]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767]
private theorem hMF_o5 : cFastB 55 52 24 224 52 55 = 794 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 794 = 28 := by decide +kernel
private theorem hML_o5 : buildCMid 55 52 24 224 (nmin (169 + 1) 52) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 794 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 169 55 52 24 = (113302, 11067891, 3984777) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 124 55 52 24 80 90 0 = 734506 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 124 55 52 24 80 10 734506 = 4043142 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 124 55 52 24 10 0 4043142 = 4068937 := by decide +kernel
private theorem hTR_o5 : triRankFastB 124 169 55 52 24 = 4068937 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 169 55 52 24 224 5 28 cML_o5 rIL_o5 794 40 239 0 0 = (871451, 7858835) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 169 55 52 24 224 5 28 cML_o5 rIL_o5 794 40 199 871451 7858835 = (4526520, 70388244) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 169 55 52 24 224 5 28 cML_o5 rIL_o5 794 40 159 4526520 70388244 = (7487773, 212527458) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 169 55 52 24 224 5 28 cML_o5 rIL_o5 794 40 119 7487773 212527458 = (9180493, 359447018) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 169 55 52 24 224 5 28 cML_o5 rIL_o5 794 40 79 9180493 359447018 = (9671829, 419568135) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 169 55 52 24 224 5 28 cML_o5 rIL_o5 794 40 39 9671829 419568135 = (9677804, 420494761) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 169 55 52 24 224 5 28 cML_o5 rIL_o5 794 39 0 9677804 420494761 = (9677804, 420494761) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 169 55 52 24 224 5 = (9677804, 420494761) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 55 + 224 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  exact hPK_o5_6
private theorem row_o5_ok : rowCheck win0.lo win0.hi 1 (win0.ones 5) = true := by
  change rowCheck 701 975 1 ⟨124, 169, 55, 52, 24, 5, 96616⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win0.o6: S=128, D=174, w=54, t=54, u=24, g=6, A=8165
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 499, 522, 544, 565, 585, 604, 622, 639, 655, 670, 684, 697, 709, 720, 730, 739, 747, 754, 760, 765, 769, 772, 774]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749]
private theorem hMF_o6 : cFastB 54 54 24 228 54 54 = 775 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 775 = 27 := by decide +kernel
private theorem hML_o6 : buildCMid 54 54 24 228 (nmin (174 + 1) 54) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 775 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 174 54 54 24 = (114700, 11476200, 3986200) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 128 54 54 24 80 95 0 = 683856 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 128 54 54 24 80 15 683856 = 4215870 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 128 54 54 24 15 0 4215870 = 4295770 := by decide +kernel
private theorem hTR_o6 : triRankFastB 128 174 54 54 24 = 4295770 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 174 54 54 24 228 6 27 cML_o6 rIL_o6 775 40 242 0 0 = (895251, 8967642) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 174 54 54 24 228 6 27 cML_o6 rIL_o6 775 40 202 895251 8967642 = (4593664, 77987382) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 174 54 54 24 228 6 27 cML_o6 rIL_o6 775 40 162 4593664 77987382 = (7564532, 228870897) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 174 54 54 24 228 6 27 cML_o6 rIL_o6 775 40 122 7564532 228870897 = (9296272, 384292997) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 174 54 54 24 228 6 27 cML_o6 rIL_o6 775 40 82 9296272 384292997 = (9835998, 452150039) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 174 54 54 24 228 6 27 cML_o6 rIL_o6 775 40 42 9835998 452150039 = (9845739, 453690165) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 174 54 54 24 228 6 27 cML_o6 rIL_o6 775 40 2 9845739 453690165 = (9845739, 453690165) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 174 54 54 24 228 6 27 cML_o6 rIL_o6 775 2 0 9845739 453690165 = (9845739, 453690165) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 174 54 54 24 228 6 = (9845739, 453690165) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 54 + 228 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win0.lo win0.hi 1 (win0.ones 6) = true := by
  change rowCheck 701 975 1 ⟨128, 174, 54, 54, 24, 6, 8165⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win0.o7: S=132, D=180, w=58, t=55, u=25, g=7, A=20214
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 584, 608, 631, 653, 674, 694, 713, 731, 748, 764, 779, 793, 806, 818, 829, 839, 848, 856, 863, 869, 874]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877]
private theorem hMF_o7 : cFastB 58 55 25 238 55 58 = 878 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 878 = 29 := by decide +kernel
private theorem hML_o7 : buildCMid 58 55 25 238 (nmin (180 + 1) 55) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 878 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 180 58 55 25 = (133622, 13885776, 4954093) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 132 58 55 25 80 101 0 = 752212 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 132 58 55 25 80 21 752212 = 4903456 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 132 58 55 25 21 0 4903456 = 5110663 := by decide +kernel
private theorem hTR_o7 : triRankFastB 132 180 58 55 25 = 5110663 := by
  apply triRankFastB_of_chunk
  rw [show 180 + 1 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 180 58 55 25 238 7 29 cML_o7 rIL_o7 878 40 256 0 0 = (925001, 10189338) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 180 58 55 25 238 7 29 cML_o7 rIL_o7 878 40 216 925001 10189338 = (5093700, 87622220) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 180 58 55 25 238 7 29 cML_o7 rIL_o7 878 40 176 5093700 87622220 = (8677671, 262821012) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 180 58 55 25 238 7 29 cML_o7 rIL_o7 878 40 136 8677671 262821012 = (10859391, 454701892) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 180 58 55 25 238 7 29 cML_o7 rIL_o7 878 40 96 10859391 454701892 = (11663541, 555092092) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 180 58 55 25 238 7 29 cML_o7 rIL_o7 878 40 56 11663541 555092092 = (11701681, 561081957) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 180 58 55 25 238 7 29 cML_o7 rIL_o7 878 40 16 11701681 561081957 = (11701681, 561081957) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 180 58 55 25 238 7 29 cML_o7 rIL_o7 878 16 0 11701681 561081957 = (11701681, 561081957) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 180 58 55 25 238 7 = (11701681, 561081957) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 58 + 238 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  exact hPK_o7_7
private theorem row_o7_ok : rowCheck win0.lo win0.hi 1 (win0.ones 7) = true := by
  change rowCheck 701 975 1 ⟨132, 180, 58, 55, 25, 7, 20214⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win0.o8: S=136, D=185, w=57, t=57, u=25, g=8, A=17626
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 558, 582, 605, 627, 648, 668, 687, 705, 722, 738, 753, 767, 780, 792, 803, 813, 822, 830, 837, 843, 848, 852, 855, 857]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853]
private theorem hMF_o8 : cFastB 57 57 25 242 57 57 = 858 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 858 = 29 := by decide +kernel
private theorem hML_o8 : buildCMid 57 57 25 242 (nmin (185 + 1) 57) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 858 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 185 57 57 25 = (135135, 14362634, 4953793) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 136 57 57 25 80 106 0 = 700384 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 136 57 57 25 80 26 700384 = 4993169 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 136 57 57 25 26 0 4993169 = 5377280 := by decide +kernel
private theorem hTR_o8 : triRankFastB 136 185 57 57 25 = 5377280 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 185 57 57 25 242 8 29 cML_o8 rIL_o8 858 40 259 0 0 = (948801, 11399295) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 185 57 57 25 242 8 29 cML_o8 rIL_o8 858 40 219 948801 11399295 = (5172104, 95955836) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 185 57 57 25 242 8 29 cML_o8 rIL_o8 858 40 179 5172104 95955836 = (8770371, 281156586) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 185 57 57 25 242 8 29 cML_o8 rIL_o8 858 40 139 8770371 281156586 = (10997131, 483065086) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 185 57 57 25 242 8 29 cML_o8 rIL_o8 858 40 99 10997131 483065086 = (11866761, 594303166) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 185 57 57 25 242 8 29 cML_o8 rIL_o8 858 40 59 11866761 594303166 = (11918087, 602524232) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 185 57 57 25 242 8 29 cML_o8 rIL_o8 858 40 19 11918087 602524232 = (11918087, 602524232) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 185 57 57 25 242 8 29 cML_o8 rIL_o8 858 19 0 11918087 602524232 = (11918087, 602524232) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 185 57 57 25 242 8 = (11918087, 602524232) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 57 + 242 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  exact hPK_o8_7
private theorem row_o8_ok : rowCheck win0.lo win0.hi 1 (win0.ones 8) = true := by
  change rowCheck 701 975 1 ⟨136, 185, 57, 57, 25, 8, 17626⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win0.o9: S=162, D=220, w=73, t=73, u=32, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 890, 921, 951, 980, 1008, 1035, 1061, 1086, 1110, 1133, 1155, 1176, 1196, 1215, 1233, 1250, 1266, 1281, 1295, 1308, 1320, 1331, 1341, 1350, 1358, 1365, 1371, 1376, 1380, 1383, 1385]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366]
private theorem hMF_o9 : cFastB 73 73 32 293 73 73 = 1386 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1386 = 37 := by decide +kernel
private theorem hML_o9 : buildCMid 73 73 32 293 (nmin (220 + 1) 73) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1386 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 220 73 73 32 = (255717, 32631060, 11991804) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 162 73 73 32 80 141 0 = 1018623 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 162 73 73 32 80 61 1018623 = 7913691 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 162 73 73 32 61 0 7913691 = 11976708 := by decide +kernel
private theorem hTR_o9 : triRankFastB 162 220 73 73 32 = 11976708 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 326 0 0 = (1198701, 6000426) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 286 1198701 6000426 = (8091267, 69658252) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 246 8091267 69658252 = (16959427, 285076918) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 206 16959427 285076918 = (23926727, 686043538) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 166 23926727 686043538 = (28683607, 1146290758) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 126 28683607 1146290758 = (31229057, 1490214008) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 86 31229057 1490214008 = (31888077, 1602640438) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 46 31888077 1602640438 = (31895082, 1604078626) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 6 31895082 1604078626 = (31895082, 1604078626) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 6 0 31895082 1604078626 = (31895082, 1604078626) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 220 73 73 32 293 1 = (31895082, 1604078626) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 73 + 293 = 40 + 326 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 326 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win0.lo win0.hi 1 (win0.ones 9) = true := by
  change rowCheck 701 975 1 ⟨162, 220, 73, 73, 32, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win0.h0: S=77, D=104, w=33, t=33, u=15, g=1, A=87
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 199, 213, 226, 238, 249, 259, 268, 276, 283, 289, 294, 298, 301, 303]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303]
private theorem hMF_h0 : cFastB 33 33 15 137 33 33 = 304 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 304 = 17 := by decide +kernel
private theorem hML_h0 : buildCMid 33 33 15 137 (nmin (104 + 1) 33) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 304 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 104 33 33 15 = (26904, 1613176, 569936) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 77 33 33 15 80 25 0 = 451483 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 77 33 33 15 25 0 451483 = 611945 := by decide +kernel
private theorem hTR_h0 : triRankFastB 77 104 33 33 15 = 611945 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 104 33 33 15 137 1 17 cML_h0 rIL_h0 304 40 130 0 0 = (476635, 2559136) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 104 33 33 15 137 1 17 cML_h0 rIL_h0 304 40 90 476635 2559136 = (1242624, 20638000) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 104 33 33 15 137 1 17 cML_h0 rIL_h0 304 40 50 1242624 20638000 = (1532184, 37787264) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 104 33 33 15 137 1 17 cML_h0 rIL_h0 304 40 10 1532184 37787264 = (1541040, 38572984) := by decide +kernel
private theorem hPK_h0_4 : pluckerChunk 104 33 33 15 137 1 17 cML_h0 rIL_h0 304 10 0 1541040 38572984 = (1541040, 38572984) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 104 33 33 15 137 1 = (1541040, 38572984) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 33 + 137 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_3]
  exact hPK_h0_4
private theorem row_h0_ok : rowCheck win0.lo win0.hi 2 (win0.h0) = true := by
  change rowCheck 701 975 2 ⟨77, 104, 33, 33, 15, 1, 87⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win0.h1: S=122, D=166, w=52, t=52, u=23, g=21, A=174
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 467, 489, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714, 717, 719]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713]
private theorem hMF_h1 : cFastB 52 52 23 218 52 52 = 720 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 720 = 26 := by decide +kernel
private theorem hML_h1 : buildCMid 52 52 23 218 (nmin (166 + 1) 52) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 21 720 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 166 52 52 23 = (101520, 9701700, 3394260) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 122 52 52 23 80 87 0 = 670179 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 122 52 52 23 80 7 670179 = 3604845 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 122 52 52 23 7 0 3604845 = 3614715 := by decide +kernel
private theorem hTR_h1 : triRankFastB 122 166 52 52 23 = 3614715 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 166 52 52 23 218 21 26 cML_h1 rIL_h1 720 40 230 0 0 = (758401, 18978860) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 166 52 52 23 218 21 26 cML_h1 rIL_h1 720 40 190 758401 18978860 = (3567257, 122662178) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 166 52 52 23 218 21 26 cML_h1 rIL_h1 720 40 150 3567257 122662178 = (5464697, 262293658) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 166 52 52 23 218 21 26 cML_h1 rIL_h1 720 40 110 5464697 262293658 = (6213301, 345599530) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 166 52 52 23 218 21 26 cML_h1 rIL_h1 720 40 70 6213301 345599530 = (6243150, 349908591) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 166 52 52 23 218 21 26 cML_h1 rIL_h1 720 40 30 6243150 349908591 = (6243150, 349908591) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 166 52 52 23 218 21 26 cML_h1 rIL_h1 720 30 0 6243150 349908591 = (6243150, 349908591) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 166 52 52 23 218 21 = (6243150, 349908591) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 52 + 218 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win0.lo win0.hi 2 (win0.h1) = true := by
  change rowCheck 701 975 2 ⟨122, 166, 52, 52, 23, 21, 174⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win0_ok : windowCheck win0 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
