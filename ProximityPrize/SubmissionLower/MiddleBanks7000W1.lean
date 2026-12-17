import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win1.o0: S=86, D=117, w=36, t=35, u=15, g=0, A=11316
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342]
private theorem hMF_o0 : cFastB 36 35 15 153 35 36 = 351 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 351 = 18 := by decide +kernel
private theorem hML_o0 : buildCMid 36 35 15 153 (nmin (117 + 1) 35) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 351 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 117 36 35 15 = (35118, 2358903, 805000) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 86 36 35 15 80 38 0 = 465225 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 86 36 35 15 38 0 465225 = 887790 := by decide +kernel
private theorem hTR_o0 : triRankFastB 86 117 36 35 15 = 887790 := by
  apply triRankFastB_of_chunk
  rw [show 117 + 1 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 117 36 35 15 153 0 18 cML_o0 rIL_o0 351 40 149 0 0 = (576081, 2388168) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 117 36 35 15 153 0 18 cML_o0 rIL_o0 351 40 109 576081 2388168 = (1691066, 24040162) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 117 36 35 15 153 0 18 cML_o0 rIL_o0 351 40 69 1691066 24040162 = (2266650, 56038178) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 117 36 35 15 153 0 18 cML_o0 rIL_o0 351 40 29 2266650 56038178 = (2357651, 63995538) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 117 36 35 15 153 0 18 cML_o0 rIL_o0 351 29 0 2357651 63995538 = (2357651, 63995538) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 117 36 35 15 153 0 = (2357651, 63995538) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 36 + 153 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  exact hPK_o0_4
private theorem row_o0_ok : rowCheck win1.lo win1.hi 1 (win1.ones 0) = true := by
  change rowCheck 1751 2100 1 ⟨86, 117, 36, 35, 15, 0, 11316⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win1.o1: S=91, D=124, w=39, t=38, u=17, g=1, A=11850
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 278, 294, 309, 323, 336, 348, 359, 369, 378, 386, 393, 399, 404, 408, 411]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397]
private theorem hMF_o1 : cFastB 39 38 17 163 38 39 = 413 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 413 = 20 := by decide +kernel
private theorem hML_o1 : buildCMid 39 38 17 163 (nmin (124 + 1) 38) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 413 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 124 39 38 17 = (43591, 3112136, 1088013) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 91 39 38 17 80 45 0 = 518300 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 91 39 38 17 45 0 518300 = 1158185 := by decide +kernel
private theorem hTR_o1 : triRankFastB 91 124 39 38 17 = 1158185 := by
  apply triRankFastB_of_chunk
  rw [show 124 + 1 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 124 39 38 17 163 1 20 cML_o1 rIL_o1 413 40 162 0 0 = (626038, 3159625) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 124 39 38 17 163 1 20 cML_o1 rIL_o1 413 40 122 626038 3159625 = (2036855, 30121460) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 124 39 38 17 163 1 20 cML_o1 rIL_o1 413 40 82 2036855 30121460 = (2819675, 73296060) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 124 39 38 17 163 1 20 cML_o1 rIL_o1 413 40 42 2819675 73296060 = (2992785, 88634039) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 124 39 38 17 163 1 20 cML_o1 rIL_o1 413 40 2 2992785 88634039 = (2992785, 88634039) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 124 39 38 17 163 1 20 cML_o1 rIL_o1 413 2 0 2992785 88634039 = (2992785, 88634039) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 124 39 38 17 163 1 = (2992785, 88634039) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 39 + 163 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win1.lo win1.hi 1 (win1.ones 1) = true := by
  change rowCheck 1751 2100 1 ⟨91, 124, 39, 38, 17, 1, 11850⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win1.o2: S=100, D=136, w=42, t=40, u=18, g=2, A=33584
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 322, 339, 355, 370, 384, 397, 409, 420, 430, 439, 447, 454, 460, 465, 469]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453]
private theorem hMF_o2 : cFastB 42 40 18 178 40 42 = 472 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 472 = 21 := by decide +kernel
private theorem hML_o2 : buildCMid 42 40 18 178 (nmin (136 + 1) 40) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 472 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 136 42 40 18 = (54813, 4280428, 1469852) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 100 42 40 18 80 57 0 = 540688 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 100 42 40 18 57 0 540688 = 1609400 := by decide +kernel
private theorem hTR_o2 : triRankFastB 100 136 42 40 18 = 1609400 := by
  apply triRankFastB_of_chunk
  rw [show 136 + 1 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 136 42 40 18 178 2 21 cML_o2 rIL_o2 472 40 180 0 0 = (692598, 4178235) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 136 42 40 18 178 2 21 cML_o2 rIL_o2 472 40 140 692598 4178235 = (2505996, 38673736) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 136 42 40 18 178 2 21 cML_o2 rIL_o2 472 40 100 2505996 38673736 = (3614836, 99645356) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 136 42 40 18 178 2 21 cML_o2 rIL_o2 472 40 60 3614836 99645356 = (3984387, 133228672) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 136 42 40 18 178 2 21 cML_o2 rIL_o2 472 40 20 3984387 133228672 = (3991580, 134102684) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 136 42 40 18 178 2 21 cML_o2 rIL_o2 472 20 0 3991580 134102684 = (3991580, 134102684) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 136 42 40 18 178 2 = (3991580, 134102684) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 42 + 178 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  exact hPK_o2_5
private theorem row_o2_ok : rowCheck win1.lo win1.hi 1 (win1.ones 2) = true := by
  change rowCheck 1751 2100 1 ⟨100, 136, 42, 40, 18, 2, 33584⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win1.o3: S=105, D=143, w=44, t=43, u=19, g=3, A=26895
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 349, 367, 384, 400, 415, 429, 442, 454, 465, 475, 484, 492, 499, 505, 510, 514, 517]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511]
private theorem hMF_o3 : cFastB 44 43 19 187 43 44 = 519 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 519 = 22 := by decide +kernel
private theorem hML_o3 : buildCMid 44 43 19 187 (nmin (143 + 1) 43) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 519 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 143 44 43 19 = (63340, 5201180, 1785160) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 105 44 43 19 80 64 0 = 560668 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 105 44 43 19 64 0 560668 = 1947912 := by decide +kernel
private theorem hTR_o3 : triRankFastB 105 143 44 43 19 = 1947912 := by
  apply triRankFastB_of_chunk
  rw [show 143 + 1 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  exact hTR_o3_1
private theorem hPK_o3_0 : pluckerChunk 143 44 43 19 187 3 22 cML_o3 rIL_o3 519 40 191 0 0 = (728651, 5120197) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 143 44 43 19 187 3 22 cML_o3 rIL_o3 519 40 151 728651 5120197 = (2827664, 45771046) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 143 44 43 19 187 3 22 cML_o3 rIL_o3 519 40 111 2827664 45771046 = (4172484, 119887146) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 143 44 43 19 187 3 22 cML_o3 rIL_o3 519 40 71 4172484 119887146 = (4693844, 167826138) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 143 44 43 19 187 3 22 cML_o3 rIL_o3 519 40 31 4693844 167826138 = (4718899, 170898168) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 143 44 43 19 187 3 22 cML_o3 rIL_o3 519 31 0 4718899 170898168 = (4718899, 170898168) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 143 44 43 19 187 3 = (4718899, 170898168) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 44 + 187 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  exact hPK_o3_5
private theorem row_o3_ok : rowCheck win1.lo win1.hi 1 (win1.ones 3) = true := by
  change rowCheck 1751 2100 1 ⟨105, 143, 44, 43, 19, 3, 26895⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win1.o4: S=114, D=155, w=49, t=46, u=20, g=4, A=13754
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 440, 459, 477, 494, 510, 525, 539, 552, 564, 575, 585, 594, 602, 609, 615, 620]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620]
private theorem hMF_o4 : cFastB 49 46 20 204 46 49 = 624 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 624 = 24 := by decide +kernel
private theorem hML_o4 : buildCMid 49 46 20 204 (nmin (155 + 1) 46) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 624 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 155 49 46 20 = (82195, 7334325, 2553930) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 114 49 46 20 80 76 0 = 628949 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 114 49 46 20 76 0 628949 = 2740059 := by decide +kernel
private theorem hTR_o4 : triRankFastB 114 155 49 46 20 = 2740059 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  exact hTR_o4_1
private theorem hPK_o4_0 : pluckerChunk 155 49 46 20 204 4 24 cML_o4 rIL_o4 624 40 213 0 0 = (794101, 6370677) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 155 49 46 20 204 4 24 cML_o4 rIL_o4 624 40 173 794101 6370677 = (3519319, 56680919) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 155 49 46 20 204 4 24 cML_o4 rIL_o4 624 40 133 3519319 56680919 = (5450850, 158200828) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 155 49 46 20 204 4 24 cML_o4 rIL_o4 624 40 93 5450850 158200828 = (6384405, 242840292) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 155 49 46 20 204 4 24 cML_o4 rIL_o4 624 40 53 6384405 242840292 = (6514489, 258842673) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 155 49 46 20 204 4 24 cML_o4 rIL_o4 624 40 13 6514489 258842673 = (6514489, 258842673) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 155 49 46 20 204 4 24 cML_o4 rIL_o4 624 13 0 6514489 258842673 = (6514489, 258842673) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 155 49 46 20 204 4 = (6514489, 258842673) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 49 + 204 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  exact hPK_o4_6
private theorem row_o4_ok : rowCheck win1.lo win1.hi 1 (win1.ones 4) = true := by
  change rowCheck 1751 2100 1 ⟨114, 155, 49, 46, 20, 4, 13754⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win1.o5: S=120, D=163, w=51, t=48, u=21, g=5, A=16271
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 472, 492, 511, 529, 546, 562, 577, 591, 604, 616, 627, 637, 646, 654, 661, 667, 672]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657]
private theorem hMF_o5 : cFastB 51 48 21 214 48 51 = 676 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 676 = 26 := by decide +kernel
private theorem hML_o5 : buildCMid 51 48 21 214 (nmin (163 + 1) 48) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 676 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 163 51 48 21 = (93771, 8788624, 3038631) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 120 51 48 21 80 84 0 = 644619 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 120 51 48 21 80 4 644619 = 3296445 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 120 51 48 21 4 0 3296445 = 3298800 := by decide +kernel
private theorem hTR_o5 : triRankFastB 120 163 51 48 21 = 3298800 := by
  apply triRankFastB_of_chunk
  rw [show 163 + 1 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 163 51 48 21 214 5 26 cML_o5 rIL_o5 676 40 225 0 0 = (835751, 7538501) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 163 51 48 21 214 5 26 cML_o5 rIL_o5 676 40 185 835751 7538501 = (3915537, 65750912) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 163 51 48 21 214 5 26 cML_o5 rIL_o5 676 40 145 3915537 65750912 = (6202646, 185907111) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 163 51 48 21 214 5 26 cML_o5 rIL_o5 676 40 105 6202646 185907111 = (7408247, 295734285) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 163 51 48 21 214 5 26 cML_o5 rIL_o5 676 40 65 7408247 295734285 = (7652912, 326295288) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 163 51 48 21 214 5 26 cML_o5 rIL_o5 676 40 25 7652912 326295288 = (7652912, 326295288) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 163 51 48 21 214 5 26 cML_o5 rIL_o5 676 25 0 7652912 326295288 = (7652912, 326295288) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 163 51 48 21 214 5 = (7652912, 326295288) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 51 + 214 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  exact hPK_o5_6
private theorem row_o5_ok : rowCheck win1.lo win1.hi 1 (win1.ones 5) = true := by
  change rowCheck 1751 2100 1 ⟨120, 163, 51, 48, 21, 5, 16271⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win1.o6: S=124, D=169, w=53, t=50, u=22, g=6, A=48646
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 505, 526, 546, 565, 583, 600, 616, 631, 645, 658, 670, 681, 691, 700, 708, 715, 721, 726]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721]
private theorem hMF_o6 : cFastB 53 50 22 222 50 53 = 730 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 730 = 27 := by decide +kernel
private theorem hML_o6 : buildCMid 53 50 22 222 (nmin (169 + 1) 50) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 730 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 169 53 50 22 = (104906, 10198065, 3537873) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 124 53 50 22 80 90 0 = 659340 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 124 53 50 22 80 10 659340 = 3767439 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 124 53 50 22 10 0 3767439 = 3793234 := by decide +kernel
private theorem hTR_o6 : triRankFastB 124 169 53 50 22 = 3793234 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 169 53 50 22 222 6 27 cML_o6 rIL_o6 730 40 235 0 0 = (865501, 8670947) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 169 53 50 22 222 6 27 cML_o6 rIL_o6 730 40 195 865501 8670947 = (4261890, 74313549) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 169 53 50 22 222 6 27 cML_o6 rIL_o6 730 40 155 4261890 74313549 = (6885670, 211754417) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 169 53 50 22 222 6 27 cML_o6 rIL_o6 730 40 115 6885670 211754417 = (8341670, 344526537) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 169 53 50 22 222 6 27 cML_o6 rIL_o6 730 40 75 8341670 344526537 = (8710845, 391103010) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 169 53 50 22 222 6 27 cML_o6 rIL_o6 730 40 35 8710845 391103010 = (8711990, 391286519) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 169 53 50 22 222 6 27 cML_o6 rIL_o6 730 35 0 8711990 391286519 = (8711990, 391286519) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 169 53 50 22 222 6 = (8711990, 391286519) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 53 + 222 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  exact hPK_o6_6
private theorem row_o6_ok : rowCheck win1.lo win1.hi 1 (win1.ones 6) = true := by
  change rowCheck 1751 2100 1 ⟨124, 169, 53, 50, 22, 6, 48646⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win1.o7: S=130, D=177, w=55, t=55, u=22, g=7, A=11888
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 551, 572, 592, 611, 629, 646, 662, 677, 691, 704, 716, 727, 737, 746, 754, 761, 767, 772, 776, 779, 781]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757]
private theorem hMF_o7 : cFastB 55 55 22 232 55 55 = 782 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 782 = 27 := by decide +kernel
private theorem hML_o7 : buildCMid 55 55 22 232 (nmin (177 + 1) 55) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 782 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 177 55 55 22 = (117691, 11979067, 4116816) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 130 55 55 22 80 98 0 = 672732 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 130 55 55 22 80 18 672732 = 4333980 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 130 55 55 22 18 0 4333980 = 4467645 := by decide +kernel
private theorem hTR_o7 : triRankFastB 130 177 55 55 22 = 4467645 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 177 55 55 22 232 7 27 cML_o7 rIL_o7 782 40 247 0 0 = (907151, 9993471) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 177 55 55 22 232 7 27 cML_o7 rIL_o7 782 40 207 907151 9993471 = (4662711, 84350650) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 177 55 55 22 232 7 27 cML_o7 rIL_o7 782 40 167 4662711 84350650 = (7699904, 242637726) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 177 55 55 22 232 7 27 cML_o7 rIL_o7 782 40 127 7699904 242637726 = (9486544, 405538266) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 177 55 55 22 232 7 27 cML_o7 rIL_o7 782 40 87 9486544 405538266 = (10061983, 478898846) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 177 55 55 22 232 7 27 cML_o7 rIL_o7 782 40 47 10061983 478898846 = (10074233, 480859840) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 177 55 55 22 232 7 27 cML_o7 rIL_o7 782 40 7 10074233 480859840 = (10074233, 480859840) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 177 55 55 22 232 7 27 cML_o7 rIL_o7 782 7 0 10074233 480859840 = (10074233, 480859840) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 177 55 55 22 232 7 = (10074233, 480859840) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 55 + 232 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  exact hPK_o7_7
private theorem row_o7_ok : rowCheck win1.lo win1.hi 1 (win1.ones 7) = true := by
  change rowCheck 1751 2100 1 ⟨130, 177, 55, 55, 22, 7, 11888⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win1.o8: S=132, D=179, w=58, t=55, u=25, g=8, A=19506
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 584, 608, 631, 653, 674, 694, 713, 731, 748, 764, 779, 793, 806, 818, 829, 839, 848, 856, 863, 869, 874]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853]
private theorem hMF_o8 : cFastB 58 55 25 237 55 58 = 878 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 878 = 29 := by decide +kernel
private theorem hML_o8 : buildCMid 58 55 25 237 (nmin (179 + 1) 55) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 878 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 179 58 55 25 = (132744, 13727736, 4920676) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 132 58 55 25 80 100 0 = 781444 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 132 58 55 25 80 20 781444 = 4929253 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 132 58 55 25 20 0 4929253 = 5110588 := by decide +kernel
private theorem hTR_o8 : triRankFastB 132 179 58 55 25 = 5110588 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 179 58 55 25 237 8 29 cML_o8 rIL_o8 878 40 255 0 0 = (913101, 10971861) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 179 58 55 25 237 8 29 cML_o8 rIL_o8 878 40 215 913101 10971861 = (5013502, 92022177) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 179 58 55 25 237 8 29 cML_o8 rIL_o8 878 40 175 5013502 92022177 = (8498841, 268674908) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 179 58 55 25 237 8 29 cML_o8 rIL_o8 878 40 135 8498841 268674908 = (10580881, 455549028) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 179 58 55 25 237 8 29 cML_o8 rIL_o8 878 40 95 10580881 455549028 = (11295011, 545797490) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 179 58 55 25 237 8 29 cML_o8 rIL_o8 878 40 55 11295011 545797490 = (11318147, 549473739) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 179 58 55 25 237 8 29 cML_o8 rIL_o8 878 40 15 11318147 549473739 = (11318147, 549473739) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 179 58 55 25 237 8 29 cML_o8 rIL_o8 878 15 0 11318147 549473739 = (11318147, 549473739) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 179 58 55 25 237 8 = (11318147, 549473739) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 58 + 237 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  exact hPK_o8_7
private theorem row_o8_ok : rowCheck win1.lo win1.hi 1 (win1.ones 8) = true := by
  change rowCheck 1751 2100 1 ⟨132, 179, 58, 55, 25, 8, 19506⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win1.h0: S=47, D=64, w=19, t=19, u=8, g=1, A=76
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem hMF_h0 : cFastB 19 19 8 83 19 19 = 108 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem hML_h0 : buildCMid 19 19 8 83 (nmin (64 + 1) 19) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 108 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 64 19 19 8 = (5994, 219276, 72252) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 47 19 19 8 65 0 0 = 83879 := by decide +kernel
private theorem hTR_h0 : triRankFastB 47 64 19 19 8 = 83879 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 64 19 19 8 83 1 10 cML_h0 rIL_h0 108 40 62 0 0 = (139335, 1209379) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 64 19 19 8 83 1 10 cML_h0 rIL_h0 108 40 22 139335 1209379 = (204335, 3347453) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 64 19 19 8 83 1 10 cML_h0 rIL_h0 108 22 0 204335 3347453 = (204336, 3347517) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 64 19 19 8 83 1 = (204336, 3347517) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 19 + 83 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win1.lo win1.hi 2 (win1.h0) = true := by
  change rowCheck 1751 2100 2 ⟨47, 64, 19, 19, 8, 1, 76⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win1.h1: S=110, D=149, w=47, t=47, u=21, g=18, A=151
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591, 593]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576]
private theorem hMF_h1 : cFastB 47 47 21 196 47 47 = 594 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 594 = 24 := by decide +kernel
private theorem hML_h1 : buildCMid 47 47 21 196 (nmin (149 + 1) 47) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 18 594 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 149 47 47 21 = (75141, 6450939, 2270818) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 110 47 47 21 80 70 0 = 635134 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 110 47 47 21 70 0 635134 = 2426011 := by decide +kernel
private theorem hTR_h1 : triRankFastB 110 149 47 47 21 = 2426011 := by
  apply triRankFastB_of_chunk
  rw [show 149 + 1 = 80 + 70 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 149 47 47 21 196 18 24 cML_h1 rIL_h1 594 40 203 0 0 = (675101, 14873311) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 149 47 47 21 196 18 24 cML_h1 rIL_h1 594 40 163 675101 14873311 = (2743095, 90227204) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 149 47 47 21 196 18 24 cML_h1 rIL_h1 594 40 123 2743095 90227204 = (3932575, 178602384) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 149 47 47 21 196 18 24 cML_h1 rIL_h1 594 40 83 3932575 178602384 = (4215365, 209436995) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 149 47 47 21 196 18 24 cML_h1 rIL_h1 594 40 43 4215365 209436995 = (4215365, 209436995) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 149 47 47 21 196 18 24 cML_h1 rIL_h1 594 40 3 4215365 209436995 = (4215365, 209436995) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 149 47 47 21 196 18 24 cML_h1 rIL_h1 594 3 0 4215365 209436995 = (4215365, 209436995) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 149 47 47 21 196 18 = (4215365, 209436995) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 47 + 196 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win1.lo win1.hi 2 (win1.h1) = true := by
  change rowCheck 1751 2100 2 ⟨110, 149, 47, 47, 21, 18, 151⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win1_ok : windowCheck win1 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
