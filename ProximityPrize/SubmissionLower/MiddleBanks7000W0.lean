import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win0.o0: S=85, D=116, w=36, t=35, u=15, g=0, A=67142
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342]
private theorem hMF_o0 : cFastB 36 35 15 152 35 36 = 351 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 351 = 18 := by decide +kernel
private theorem hML_o0 : buildCMid 36 35 15 152 (nmin (116 + 1) 35) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 351 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 116 36 35 15 = (34767, 2317836, 796740) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 85 36 35 15 80 37 0 = 465225 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 85 36 35 15 37 0 465225 = 863904 := by decide +kernel
private theorem hTR_o0 : triRankFastB 85 116 36 35 15 = 863904 := by
  apply triRankFastB_of_chunk
  rw [show 116 + 1 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 116 36 35 15 152 0 18 cML_o0 rIL_o0 351 40 148 0 0 = (570301, 2364529) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 116 36 35 15 152 0 18 cML_o0 rIL_o0 351 40 108 570301 2364529 = (1671246, 23726788) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 116 36 35 15 152 0 18 cML_o0 rIL_o0 351 40 68 1671246 23726788 = (2232797, 54896217) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 116 36 35 15 152 0 18 cML_o0 rIL_o0 351 40 28 2232797 54896217 = (2316597, 62199957) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 116 36 35 15 152 0 18 cML_o0 rIL_o0 351 28 0 2316597 62199957 = (2316597, 62199957) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 116 36 35 15 152 0 = (2316597, 62199957) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 36 + 152 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  exact hPK_o0_4
private theorem row_o0_ok : rowCheck win0.lo win0.hi 1 (win0.ones 0) = true := by
  change rowCheck 1641 1750 1 ⟨85, 116, 36, 35, 15, 0, 67142⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win0.o1: S=91, D=124, w=38, t=38, u=16, g=1, A=67142
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 271, 286, 300, 313, 325, 336, 346, 355, 363, 370, 376, 381, 385, 388, 390]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377]
private theorem hMF_o1 : cFastB 38 38 16 162 38 38 = 391 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 391 = 19 := by decide +kernel
private theorem hML_o1 : buildCMid 38 38 16 162 (nmin (124 + 1) 38) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 391 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 124 38 38 16 = (41446, 2950095, 1005958) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 91 38 38 16 80 45 0 = 487658 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 91 38 38 16 45 0 487658 = 1105829 := by decide +kernel
private theorem hTR_o1 : triRankFastB 91 124 38 38 16 = 1105829 := by
  apply triRankFastB_of_chunk
  rw [show 124 + 1 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 124 38 38 16 162 1 19 cML_o1 rIL_o1 391 40 160 0 0 = (622293, 3158908) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 124 38 38 16 162 1 19 cML_o1 rIL_o1 391 40 120 622293 3158908 = (1951173, 29649424) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 124 38 38 16 162 1 19 cML_o1 rIL_o1 391 40 80 1951173 29649424 = (2680993, 70746204) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 124 38 38 16 162 1 19 cML_o1 rIL_o1 391 40 40 2680993 70746204 = (2836303, 84654825) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 124 38 38 16 162 1 19 cML_o1 rIL_o1 391 40 0 2836303 84654825 = (2836303, 84654825) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 124 38 38 16 162 1 = (2836303, 84654825) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 38 + 162 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  exact hPK_o1_4
private theorem row_o1_ok : rowCheck win0.lo win0.hi 1 (win0.ones 1) = true := by
  change rowCheck 1641 1750 1 ⟨91, 124, 38, 38, 16, 1, 67142⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win0.o2: S=97, D=132, w=41, t=40, u=17, g=2, A=14950
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432]
private theorem hMF_o2 : cFastB 41 40 17 173 40 41 = 449 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 449 = 21 := by decide +kernel
private theorem hML_o2 : buildCMid 41 40 17 173 (nmin (132 + 1) 40) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 449 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 132 41 40 17 = (50533, 3834442, 1319828) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 97 41 40 17 80 53 0 = 530554 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 97 41 40 17 53 0 530554 = 1436173 := by decide +kernel
private theorem hTR_o2 : triRankFastB 97 132 41 40 17 = 1436173 := by
  apply triRankFastB_of_chunk
  rw [show 132 + 1 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 132 41 40 17 173 2 21 cML_o2 rIL_o2 449 40 174 0 0 = (667670, 4035832) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 132 41 40 17 173 2 21 cML_o2 rIL_o2 449 40 134 667670 4035832 = (2317193, 36554793) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 132 41 40 17 173 2 21 cML_o2 rIL_o2 449 40 94 2317193 36554793 = (3287653, 90824193) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 132 41 40 17 173 2 21 cML_o2 rIL_o2 449 40 54 3287653 90824193 = (3566587, 116197497) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 132 41 40 17 173 2 21 cML_o2 rIL_o2 449 40 14 3566587 116197497 = (3568193, 116394237) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 132 41 40 17 173 2 21 cML_o2 rIL_o2 449 14 0 3568193 116394237 = (3568193, 116394237) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 132 41 40 17 173 2 = (3568193, 116394237) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 41 + 173 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  exact hPK_o2_5
private theorem row_o2_ok : rowCheck win0.lo win0.hi 1 (win0.ones 2) = true := by
  change rowCheck 1641 1750 1 ⟨97, 132, 41, 40, 17, 2, 14950⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win0.o3: S=102, D=139, w=43, t=42, u=18, g=3, A=16589
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 341, 358, 374, 389, 403, 416, 428, 439, 449, 458, 466, 473, 479, 484, 488, 491]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488]
private theorem hMF_o3 : cFastB 43 42 18 182 42 43 = 493 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 493 = 22 := by decide +kernel
private theorem hML_o3 : buildCMid 43 42 18 182 (nmin (139 + 1) 42) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 493 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 139 43 42 18 = (58442, 4667624, 1603571) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 102 43 42 18 80 60 0 = 548676 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 102 43 42 18 60 0 548676 = 1743536 := by decide +kernel
private theorem hTR_o3 : triRankFastB 102 139 43 42 18 = 1743536 := by
  apply triRankFastB_of_chunk
  rw [show 139 + 1 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  exact hTR_o3_1
private theorem hPK_o3_0 : pluckerChunk 139 43 42 18 182 3 22 cML_o3 rIL_o3 493 40 185 0 0 = (704489, 4954141) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 139 43 42 18 182 3 22 cML_o3 rIL_o3 493 40 145 704489 4954141 = (2620932, 43424192) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 139 43 42 18 182 3 22 cML_o3 rIL_o3 493 40 105 2620932 43424192 = (3804912, 109969532) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 139 43 42 18 182 3 22 cML_o3 rIL_o3 493 40 65 3804912 109969532 = (4213513, 147716832) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 139 43 42 18 182 3 22 cML_o3 rIL_o3 493 40 25 4213513 147716832 = (4223467, 148942574) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 139 43 42 18 182 3 22 cML_o3 rIL_o3 493 25 0 4223467 148942574 = (4223467, 148942574) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 139 43 42 18 182 3 = (4223467, 148942574) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 43 + 182 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  exact hPK_o3_5
private theorem row_o3_ok : rowCheck win0.lo win0.hi 1 (win0.ones 3) = true := by
  change rowCheck 1641 1750 1 ⟨102, 139, 43, 42, 18, 3, 16589⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win0.o4: S=108, D=146, w=45, t=45, u=19, g=4, A=14028
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537, 539]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522]
private theorem hMF_o4 : cFastB 45 45 19 191 45 45 = 540 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 540 = 23 := by decide +kernel
private theorem hML_o4 : buildCMid 45 45 19 191 (nmin (146 + 1) 45) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 540 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 146 45 45 19 = (67230, 5638770, 1935060) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 108 45 45 19 80 67 0 = 588904 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 108 45 45 19 67 0 588904 = 2146184 := by decide +kernel
private theorem hTR_o4 : triRankFastB 108 146 45 45 19 = 2146184 := by
  apply triRankFastB_of_chunk
  rw [show 146 + 1 = 80 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  exact hTR_o4_1
private theorem hPK_o4_0 : pluckerChunk 146 45 45 19 191 4 23 cML_o4 rIL_o4 540 40 196 0 0 = (740551, 5943726) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 146 45 45 19 191 4 23 cML_o4 rIL_o4 540 40 156 740551 5943726 = (2947194, 50904944) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 146 45 45 19 191 4 23 cML_o4 rIL_o4 540 40 116 2947194 50904944 = (4377034, 131341024) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 146 45 45 19 191 4 23 cML_o4 rIL_o4 540 40 76 4377034 131341024 = (4948070, 184637804) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 146 45 45 19 191 4 23 cML_o4 rIL_o4 540 40 36 4948070 184637804 = (4979755, 188574700) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 146 45 45 19 191 4 23 cML_o4 rIL_o4 540 36 0 4979755 188574700 = (4979755, 188574700) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 146 45 45 19 191 4 = (4979755, 188574700) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 45 + 191 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  exact hPK_o4_5
private theorem row_o4_ok : rowCheck win0.lo win0.hi 1 (win0.ones 4) = true := by
  change rowCheck 1641 1750 1 ⟨108, 146, 45, 45, 19, 4, 14028⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win0.o5: S=114, D=155, w=49, t=46, u=20, g=5, A=13730
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 440, 459, 477, 494, 510, 525, 539, 552, 564, 575, 585, 594, 602, 609, 615, 620]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605]
private theorem hMF_o5 : cFastB 49 46 20 204 46 49 = 624 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 624 = 24 := by decide +kernel
private theorem hML_o5 : buildCMid 49 46 20 204 (nmin (155 + 1) 46) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 624 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 155 49 46 20 = (82195, 7334325, 2553930) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 114 49 46 20 80 76 0 = 628949 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 114 49 46 20 76 0 628949 = 2740059 := by decide +kernel
private theorem hTR_o5 : triRankFastB 114 155 49 46 20 = 2740059 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  exact hTR_o5_1
private theorem hPK_o5_0 : pluckerChunk 155 49 46 20 204 5 24 cML_o5 rIL_o5 624 40 213 0 0 = (788151, 7111389) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 155 49 46 20 204 5 24 cML_o5 rIL_o5 624 40 173 788151 7111389 = (3477836, 60599060) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 155 49 46 20 204 5 24 cML_o5 rIL_o5 624 40 133 3477836 60599060 = (5357916, 163288760) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 155 49 46 20 204 5 24 cML_o5 rIL_o5 624 40 93 5357916 163288760 = (6240206, 245007284) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 155 49 46 20 204 5 24 cML_o5 rIL_o5 624 40 53 6240206 245007284 = (6346751, 258296962) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 155 49 46 20 204 5 24 cML_o5 rIL_o5 624 40 13 6346751 258296962 = (6346751, 258296962) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 155 49 46 20 204 5 24 cML_o5 rIL_o5 624 13 0 6346751 258296962 = (6346751, 258296962) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 155 49 46 20 204 5 = (6346751, 258296962) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 49 + 204 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  exact hPK_o5_6
private theorem row_o5_ok : rowCheck win0.lo win0.hi 1 (win0.ones 5) = true := by
  change rowCheck 1641 1750 1 ⟨114, 155, 49, 46, 20, 5, 13730⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win0.o6: S=118, D=161, w=50, t=47, u=21, g=6, A=25457
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 450, 470, 489, 507, 524, 540, 555, 569, 582, 594, 605, 615, 624, 632, 639, 645, 650]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639]
private theorem hMF_o6 : cFastB 50 47 21 211 47 50 = 654 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 654 = 25 := by decide +kernel
private theorem hML_o6 : buildCMid 50 47 21 211 (nmin (161 + 1) 47) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 654 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 161 50 47 21 = (89740, 8299770, 2857728) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 118 50 47 21 80 82 0 = 616622 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 118 50 47 21 80 2 616622 = 3089603 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 118 50 47 21 2 0 3089603 = 3090072 := by decide +kernel
private theorem hTR_o6 : triRankFastB 118 161 50 47 21 = 3090072 := by
  apply triRankFastB_of_chunk
  rw [show 161 + 1 = 80 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 82 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 161 50 47 21 211 6 25 cML_o6 rIL_o6 654 40 221 0 0 = (817901, 8196235) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 161 50 47 21 211 6 25 cML_o6 rIL_o6 654 40 181 817901 8196235 = (3733278, 68502386) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 161 50 47 21 211 6 25 cML_o6 rIL_o6 654 40 141 3733278 68502386 = (5828958, 184734906) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 161 50 47 21 211 6 25 cML_o6 rIL_o6 654 40 101 5828958 184734906 = (6878277, 283186385) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 161 50 47 21 211 6 25 cML_o6 rIL_o6 654 40 61 6878277 283186385 = (7045623, 304399120) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 161 50 47 21 211 6 25 cML_o6 rIL_o6 654 40 21 7045623 304399120 = (7045623, 304399120) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 161 50 47 21 211 6 25 cML_o6 rIL_o6 654 21 0 7045623 304399120 = (7045623, 304399120) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 161 50 47 21 211 6 = (7045623, 304399120) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 50 + 211 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  exact hPK_o6_6
private theorem row_o6_ok : rowCheck win0.lo win0.hi 1 (win0.ones 6) = true := by
  change rowCheck 1641 1750 1 ⟨118, 161, 50, 47, 21, 6, 25457⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win0.o7: S=120, D=163, w=51, t=51, u=21, g=7, A=14851
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 472, 492, 511, 529, 546, 562, 577, 591, 604, 616, 627, 637, 646, 654, 661, 667, 672, 676, 679, 681]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672]
private theorem hMF_o7 : cFastB 51 51 21 214 51 51 = 682 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 682 = 26 := by decide +kernel
private theorem hML_o7 : buildCMid 51 51 21 214 (nmin (163 + 1) 51) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 682 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 163 51 51 21 = (94457, 8861567, 3073158) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 120 51 51 21 80 84 0 = 652543 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 120 51 51 21 80 4 652543 = 3315426 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 120 51 51 21 4 0 3315426 = 3317781 := by decide +kernel
private theorem hTR_o7 : triRankFastB 120 163 51 51 21 = 3317781 := by
  apply triRankFastB_of_chunk
  rw [show 163 + 1 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 163 51 51 21 214 7 26 cML_o7 rIL_o7 682 40 225 0 0 = (823851, 9079425) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 163 51 51 21 214 7 26 cML_o7 rIL_o7 682 40 185 823851 9079425 = (3853431, 74056273) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 163 51 51 21 214 7 26 cML_o7 rIL_o7 682 40 145 3853431 74056273 = (6060896, 197723390) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 163 51 51 21 214 7 26 cML_o7 rIL_o7 682 40 105 6060896 197723390 = (7177192, 303210402) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 163 51 51 21 214 7 26 cML_o7 rIL_o7 682 40 65 7177192 303210402 = (7362476, 326886464) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 163 51 51 21 214 7 26 cML_o7 rIL_o7 682 40 25 7362476 326886464 = (7362476, 326886464) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 163 51 51 21 214 7 26 cML_o7 rIL_o7 682 25 0 7362476 326886464 = (7362476, 326886464) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 163 51 51 21 214 7 = (7362476, 326886464) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 51 + 214 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  exact hPK_o7_6
private theorem row_o7_ok : rowCheck win0.lo win0.hi 1 (win0.ones 7) = true := by
  change rowCheck 1641 1750 1 ⟨120, 163, 51, 51, 21, 7, 14851⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win0.o8: S=124, D=168, w=53, t=53, u=22, g=8, A=10093
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 505, 526, 546, 565, 583, 600, 616, 631, 645, 658, 670, 681, 691, 700, 708, 715, 721, 726, 730, 733, 735]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733]
private theorem hMF_o8 : cFastB 53 53 22 221 53 53 = 736 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 736 = 27 := by decide +kernel
private theorem hML_o8 : buildCMid 53 53 22 221 (nmin (168 + 1) 53) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 736 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 168 53 53 22 = (104880, 10152016, 3549452) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 124 53 53 22 80 89 0 = 693295 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 124 53 53 22 80 9 693295 = 3793863 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 124 53 53 22 9 0 3793863 = 3813333 := by decide +kernel
private theorem hTR_o8 : triRankFastB 124 168 53 53 22 = 3813333 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 168 53 53 22 221 8 27 cML_o8 rIL_o8 736 40 234 0 0 = (847651, 10188232) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 168 53 53 22 221 8 27 cML_o8 rIL_o8 736 40 194 847651 10188232 = (4165210, 82395420) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 168 53 53 22 221 8 27 cML_o8 rIL_o8 736 40 154 4165210 82395420 = (6677842, 222369902) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 168 53 53 22 221 8 27 cML_o8 rIL_o8 736 40 114 6677842 222369902 = (8012922, 348442942) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 168 53 53 22 221 8 27 cML_o8 rIL_o8 736 40 74 8012922 348442942 = (8289482, 384033604) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 168 53 53 22 221 8 27 cML_o8 rIL_o8 736 40 34 8289482 384033604 = (8289485, 384034106) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 168 53 53 22 221 8 27 cML_o8 rIL_o8 736 34 0 8289485 384034106 = (8289485, 384034106) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 168 53 53 22 221 8 = (8289485, 384034106) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 53 + 221 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  exact hPK_o8_6
private theorem row_o8_ok : rowCheck win0.lo win0.hi 1 (win0.ones 8) = true := by
  change rowCheck 1641 1750 1 ⟨124, 168, 53, 53, 22, 8, 10093⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win0.h0: S=56, D=76, w=23, t=23, u=10, g=1, A=76
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153]
private theorem hMF_h0 : cFastB 23 23 10 99 23 23 = 154 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 154 = 12 := by decide +kernel
private theorem hML_h0 : buildCMid 23 23 10 99 (nmin (76 + 1) 23) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 154 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 76 23 23 10 = (10087, 439285, 147983) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 56 23 23 10 77 0 0 = 167878 := by decide +kernel
private theorem hTR_h0 : triRankFastB 56 76 23 23 10 = 167878 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 76 23 23 10 99 1 12 cML_h0 rIL_h0 154 40 82 0 0 = (226135, 1657088) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 76 23 23 10 99 1 12 cML_h0 rIL_h0 154 40 42 226135 1657088 = (404801, 7342989) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 76 23 23 10 99 1 12 cML_h0 rIL_h0 154 40 2 404801 7342989 = (413402, 7865505) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 76 23 23 10 99 1 12 cML_h0 rIL_h0 154 2 0 413402 7865505 = (413402, 7865505) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 76 23 23 10 99 1 = (413402, 7865505) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 23 + 99 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win0.lo win0.hi 2 (win0.h0) = true := by
  change rowCheck 1641 1750 2 ⟨56, 76, 23, 23, 10, 1, 76⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win0.h1: S=106, D=144, w=45, t=44, u=19, g=17, A=143
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533]
private theorem hMF_h1 : cFastB 45 44 19 189 44 45 = 539 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 539 = 23 := by decide +kernel
private theorem hML_h1 : buildCMid 45 44 19 189 (nmin (144 + 1) 44) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 17 539 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 144 45 44 19 = (66050, 5472180, 1898660) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 106 45 44 19 80 65 0 = 587511 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 106 45 44 19 65 0 587511 = 2051961 := by decide +kernel
private theorem hTR_h1 : triRankFastB 106 144 45 44 19 = 2051961 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 144 45 44 19 189 17 23 cML_h1 rIL_h1 539 40 194 0 0 = (651301, 13699054) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 144 45 44 19 189 17 23 cML_h1 rIL_h1 539 40 154 651301 13699054 = (2454020, 79974055) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 144 45 44 19 189 17 23 cML_h1 rIL_h1 539 40 114 2454020 79974055 = (3427840, 152974915) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 144 45 44 19 189 17 23 cML_h1 rIL_h1 539 40 74 3427840 152974915 = (3610416, 172794934) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 144 45 44 19 189 17 23 cML_h1 rIL_h1 539 40 34 3610416 172794934 = (3610416, 172794934) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 144 45 44 19 189 17 23 cML_h1 rIL_h1 539 34 0 3610416 172794934 = (3610416, 172794934) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 144 45 44 19 189 17 = (3610416, 172794934) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 45 + 189 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win0.lo win0.hi 2 (win0.h1) = true := by
  change rowCheck 1641 1750 2 ⟨106, 144, 45, 44, 19, 17, 143⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win0_ok : windowCheck win0 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
