import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win2.o0: S=86, D=117, w=36, t=35, u=15, g=0, A=13708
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
private theorem row_o0_ok : rowCheck win2.lo win2.hi 1 (win2.ones 0) = true := by
  change rowCheck 2101 2450 1 ⟨86, 117, 36, 35, 15, 0, 13708⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win2.o1: S=94, D=128, w=39, t=38, u=17, g=1, A=24651
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 278, 294, 309, 323, 336, 348, 359, 369, 378, 386, 393, 399, 404, 408, 411]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397]
private theorem hMF_o1 : cFastB 39 38 17 167 38 39 = 413 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 413 = 20 := by decide +kernel
private theorem hML_o1 : buildCMid 39 38 17 167 (nmin (128 + 1) 38) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 413 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 128 39 38 17 = (45243, 3321114, 1130349) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 94 39 38 17 80 49 0 = 499318 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 94 39 38 17 49 0 499318 = 1249326 := by decide +kernel
private theorem hTR_o1 : triRankFastB 94 128 39 38 17 = 1249326 := by
  apply triRankFastB_of_chunk
  rw [show 128 + 1 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 128 39 38 17 167 1 20 cML_o1 rIL_o1 413 40 166 0 0 = (649782, 3277981) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 128 39 38 17 167 1 20 cML_o1 rIL_o1 413 40 126 649782 3277981 = (2126679, 31571108) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 128 39 38 17 167 1 20 cML_o1 rIL_o1 413 40 86 2126679 31571108 = (2975579, 78588988) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 128 39 38 17 167 1 20 cML_o1 rIL_o1 413 40 46 2975579 78588988 = (3196879, 98450054) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 128 39 38 17 167 1 20 cML_o1 rIL_o1 413 40 6 3196879 98450054 = (3197235, 98493467) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 128 39 38 17 167 1 20 cML_o1 rIL_o1 413 6 0 3197235 98493467 = (3197235, 98493467) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 128 39 38 17 167 1 = (3197235, 98493467) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 39 + 167 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win2.lo win2.hi 1 (win2.ones 1) = true := by
  change rowCheck 2101 2450 1 ⟨94, 128, 39, 38, 17, 1, 24651⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win2.o2: S=101, D=137, w=43, t=42, u=18, g=2, A=56786
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 341, 358, 374, 389, 403, 416, 428, 439, 449, 458, 466, 473, 479, 484, 488, 491]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475]
private theorem hMF_o2 : cFastB 43 42 18 180 42 43 = 493 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 493 = 22 := by decide +kernel
private theorem hML_o2 : buildCMid 43 42 18 180 (nmin (137 + 1) 42) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 493 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 137 43 42 18 = (57456, 4531063, 1575803) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 101 43 42 18 80 58 0 = 569850 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 101 43 42 18 58 0 569850 = 1703803 := by decide +kernel
private theorem hTR_o2 : triRankFastB 101 137 43 42 18 = 1703803 := by
  apply triRankFastB_of_chunk
  rw [show 137 + 1 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 137 43 42 18 180 2 22 cML_o2 rIL_o2 493 40 183 0 0 = (698545, 4213774) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 137 43 42 18 180 2 22 cML_o2 rIL_o2 493 40 143 698545 4213774 = (2610228, 39363834) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 137 43 42 18 180 2 22 cML_o2 rIL_o2 493 40 103 2610228 39363834 = (3800408, 103455334) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 137 43 42 18 180 2 22 cML_o2 rIL_o2 493 40 63 3800408 103455334 = (4215576, 140837767) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 137 43 42 18 180 2 22 cML_o2 rIL_o2 493 40 23 4215576 140837767 = (4226692, 142179059) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 137 43 42 18 180 2 22 cML_o2 rIL_o2 493 23 0 4226692 142179059 = (4226692, 142179059) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 137 43 42 18 180 2 = (4226692, 142179059) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 43 + 180 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  exact hPK_o2_5
private theorem row_o2_ok : rowCheck win2.lo win2.hi 1 (win2.ones 2) = true := by
  change rowCheck 2101 2450 1 ⟨101, 137, 43, 42, 18, 2, 56786⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win2.o3: S=109, D=148, w=46, t=44, u=20, g=3, A=37901
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558]
private theorem hMF_o3 : cFastB 46 44 20 194 44 46 = 564 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 564 = 23 := by decide +kernel
private theorem hML_o3 : buildCMid 46 44 20 194 (nmin (148 + 1) 44) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 564 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 148 46 44 20 = (71131, 6050634, 2094156) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 109 46 44 20 80 69 0 = 596546 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 109 46 44 20 69 0 596546 = 2276670 := by decide +kernel
private theorem hTR_o3 : triRankFastB 109 148 46 44 20 = 2276670 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  exact hTR_o3_1
private theorem hPK_o3_0 : pluckerChunk 148 46 44 20 194 3 23 cML_o3 rIL_o3 564 40 200 0 0 = (758401, 5327642) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 148 46 44 20 194 3 23 cML_o3 rIL_o3 564 40 160 758401 5327642 = (3138150, 48763903) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 148 46 44 20 194 3 23 cML_o3 rIL_o3 564 40 120 3138150 48763903 = (4740307, 133864493) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 148 46 44 20 194 3 23 cML_o3 rIL_o3 564 40 80 4740307 133864493 = (5442516, 197511431) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 148 46 44 20 194 3 23 cML_o3 rIL_o3 564 40 40 5442516 197511431 = (5505358, 205167067) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 148 46 44 20 194 3 23 cML_o3 rIL_o3 564 40 0 5505358 205167067 = (5505358, 205167067) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 148 46 44 20 194 3 = (5505358, 205167067) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 46 + 194 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  exact hPK_o3_5
private theorem row_o3_ok : rowCheck win2.lo win2.hi 1 (win2.ones 3) = true := by
  change rowCheck 2101 2450 1 ⟨109, 148, 46, 44, 20, 3, 37901⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win2.o4: S=118, D=161, w=50, t=47, u=21, g=4, A=40655
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 450, 470, 489, 507, 524, 540, 555, 569, 582, 594, 605, 615, 624, 632, 639, 645, 650]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646]
private theorem hMF_o4 : cFastB 50 47 21 211 47 50 = 654 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 654 = 25 := by decide +kernel
private theorem hML_o4 : buildCMid 50 47 21 211 (nmin (161 + 1) 47) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 654 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 161 50 47 21 = (89740, 8299770, 2857728) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 118 50 47 21 80 82 0 = 616622 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 118 50 47 21 80 2 616622 = 3089603 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 118 50 47 21 2 0 3089603 = 3090072 := by decide +kernel
private theorem hTR_o4 : triRankFastB 118 161 50 47 21 = 3090072 := by
  apply triRankFastB_of_chunk
  rw [show 161 + 1 = 80 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 82 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 161 50 47 21 211 4 25 cML_o4 rIL_o4 654 40 221 0 0 = (829801, 6655311) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 161 50 47 21 211 4 25 cML_o4 rIL_o4 654 40 181 829801 6655311 = (3816850, 60150951) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 161 50 47 21 211 4 25 cML_o4 rIL_o4 654 40 141 3816850 60150951 = (6017763, 173351338) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 161 50 47 21 211 4 25 cML_o4 rIL_o4 654 40 101 6017763 173351338 = (7172408, 277184983) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 161 50 47 21 211 4 25 cML_o4 rIL_o4 654 40 61 7172408 277184983 = (7402928, 305660401) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 161 50 47 21 211 4 25 cML_o4 rIL_o4 654 40 21 7402928 305660401 = (7402928, 305660401) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 161 50 47 21 211 4 25 cML_o4 rIL_o4 654 21 0 7402928 305660401 = (7402928, 305660401) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 161 50 47 21 211 4 = (7402928, 305660401) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 50 + 211 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  exact hPK_o4_6
private theorem row_o4_ok : rowCheck win2.lo win2.hi 1 (win2.ones 4) = true := by
  change rowCheck 2101 2450 1 ⟨118, 161, 50, 47, 21, 4, 40655⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win2.o5: S=126, D=171, w=53, t=50, u=22, g=5, A=54886
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 505, 526, 546, 565, 583, 600, 616, 631, 645, 658, 670, 681, 691, 700, 708, 715, 721, 726]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711]
private theorem hMF_o5 : cFastB 53 50 22 224 50 53 = 730 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 730 = 27 := by decide +kernel
private theorem hML_o5 : buildCMid 53 50 22 224 (nmin (171 + 1) 50) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 730 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 171 53 50 22 = (106366, 10446995, 3588397) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 126 53 50 22 80 92 0 = 659340 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 126 53 50 22 80 12 659340 = 3895215 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 126 53 50 22 12 0 3895215 = 3938076 := by decide +kernel
private theorem hTR_o5 : triRankFastB 126 171 53 50 22 = 3938076 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 171 53 50 22 224 5 27 cML_o5 rIL_o5 730 40 237 0 0 = (883351, 7965613) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 171 53 50 22 224 5 27 cML_o5 rIL_o5 730 40 197 883351 7965613 = (4370750, 70802056) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 171 53 50 22 224 5 27 cML_o5 rIL_o5 730 40 157 4370750 70802056 = (7110673, 208980514) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 171 53 50 22 224 5 27 cML_o5 rIL_o5 730 40 117 7110673 208980514 = (8683153, 349440714) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 171 53 50 22 224 5 27 cML_o5 rIL_o5 730 40 77 8683153 349440714 = (9143749, 406978262) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 171 53 50 22 224 5 27 cML_o5 rIL_o5 730 40 37 9143749 406978262 = (9149119, 407824118) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 171 53 50 22 224 5 27 cML_o5 rIL_o5 730 37 0 9149119 407824118 = (9149119, 407824118) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 171 53 50 22 224 5 = (9149119, 407824118) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 53 + 224 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  exact hPK_o5_6
private theorem row_o5_ok : rowCheck win2.lo win2.hi 1 (win2.ones 5) = true := by
  change rowCheck 2101 2450 1 ⟨126, 171, 53, 50, 22, 5, 54886⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win2.o6: S=130, D=177, w=55, t=52, u=24, g=6, A=34435
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 524, 547, 569, 590, 610, 629, 647, 664, 680, 695, 709, 722, 734, 745, 755, 764, 772, 779, 785, 790]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778]
private theorem hMF_o6 : cFastB 55 52 24 232 52 55 = 794 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 794 = 28 := by decide +kernel
private theorem hML_o6 : buildCMid 55 52 24 232 (nmin (177 + 1) 52) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 794 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 177 55 52 24 = (119654, 12169963, 4214169) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 130 55 52 24 80 98 0 = 679965 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 130 55 52 24 80 18 679965 = 4412707 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 130 55 52 24 18 0 4412707 = 4546372 := by decide +kernel
private theorem hTR_o6 : triRankFastB 130 177 55 52 24 = 4546372 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 177 55 52 24 232 6 28 cML_o6 rIL_o6 794 40 247 0 0 = (913101, 9145659) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 177 55 52 24 232 6 28 cML_o6 rIL_o6 794 40 207 913101 9145659 = (4761602, 79942062) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 177 55 52 24 232 6 28 cML_o6 rIL_o6 794 40 167 4761602 79942062 = (7913729, 237886407) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 177 55 52 24 232 6 28 cML_o6 rIL_o6 794 40 127 7913729 237886407 = (9796489, 405721367) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 177 55 52 24 232 6 28 cML_o6 rIL_o6 794 40 87 9796489 405721367 = (10442428, 486834232) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 177 55 52 24 232 6 28 cML_o6 rIL_o6 794 40 47 10442428 486834232 = (10462980, 490072541) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 177 55 52 24 232 6 28 cML_o6 rIL_o6 794 40 7 10462980 490072541 = (10462980, 490072541) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 177 55 52 24 232 6 28 cML_o6 rIL_o6 794 7 0 10462980 490072541 = (10462980, 490072541) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 177 55 52 24 232 6 = (10462980, 490072541) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 55 + 232 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win2.lo win2.hi 1 (win2.ones 6) = true := by
  change rowCheck 2101 2450 1 ⟨130, 177, 55, 52, 24, 6, 34435⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win2.o7: S=134, D=183, w=56, t=56, u=25, g=7, A=73720
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816]
private theorem hMF_o7 : cFastB 56 56 25 239 56 56 = 832 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_o7 : buildCMid 56 56 25 239 (nmin (183 + 1) 56) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 832 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 183 56 56 25 = (129792, 13634192, 4682548) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 134 56 56 25 80 104 0 = 669970 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 134 56 56 25 80 24 669970 = 4764551 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 134 56 56 25 24 0 4764551 = 5068101 := by decide +kernel
private theorem hTR_o7 : triRankFastB 134 183 56 56 25 = 5068101 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 183 56 56 25 239 7 28 cML_o7 rIL_o7 832 40 255 0 0 = (942851, 10385205) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 183 56 56 25 239 7 28 cML_o7 rIL_o7 832 40 215 942851 10385205 = (5059507, 89200036) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 183 56 56 25 239 7 28 cML_o7 rIL_o7 832 40 175 5059507 89200036 = (8525081, 264674115) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 183 56 56 25 239 7 28 cML_o7 rIL_o7 832 40 135 8525081 264674115 = (10660881, 456450555) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 183 56 56 25 239 7 28 cML_o7 rIL_o7 832 40 95 10660881 456450555 = (11483157, 560781817) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 183 56 56 25 239 7 28 cML_o7 rIL_o7 832 40 55 11483157 560781817 = (11529038, 568073087) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 183 56 56 25 239 7 28 cML_o7 rIL_o7 832 40 15 11529038 568073087 = (11529038, 568073087) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 183 56 56 25 239 7 28 cML_o7 rIL_o7 832 15 0 11529038 568073087 = (11529038, 568073087) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 183 56 56 25 239 7 = (11529038, 568073087) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 56 + 239 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  exact hPK_o7_7
private theorem row_o7_ok : rowCheck win2.lo win2.hi 1 (win2.ones 7) = true := by
  change rowCheck 2101 2450 1 ⟨134, 183, 56, 56, 25, 7, 73720⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win2.o8: S=140, D=190, w=59, t=59, u=26, g=8, A=22412
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916]
private theorem hMF_o8 : cFastB 59 59 26 249 59 59 = 918 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 918 = 30 := by decide +kernel
private theorem hML_o8 : buildCMid 59 59 26 249 (nmin (190 + 1) 59) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 918 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 190 59 59 26 = (148257, 16199181, 5627799) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 140 59 59 26 80 111 0 = 740846 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 140 59 59 26 80 31 740846 = 5443482 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 140 59 59 26 31 0 5443482 = 6082347 := by decide +kernel
private theorem hTR_o8 : triRankFastB 140 190 59 59 26 = 6082347 := by
  apply triRankFastB_of_chunk
  rw [show 190 + 1 = 80 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 111 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 190 59 59 26 249 8 30 cML_o8 rIL_o8 918 40 268 0 0 = (978551, 11755490) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 190 59 59 26 249 8 30 cML_o8 rIL_o8 918 40 228 978551 11755490 = (5545880, 99998960) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 190 59 59 26 249 8 30 cML_o8 rIL_o8 918 40 188 5545880 99998960 = (9621259, 301351825) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 190 59 59 26 249 8 30 cML_o8 rIL_o8 918 40 148 9621259 301351825 = (12231059, 532687365) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 190 59 59 26 249 8 30 cML_o8 rIL_o8 918 40 108 12231059 532687365 = (13378290, 677758006) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 190 59 59 26 249 8 30 cML_o8 rIL_o8 918 40 68 13378290 677758006 = (13494415, 696240941) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 190 59 59 26 249 8 30 cML_o8 rIL_o8 918 40 28 13494415 696240941 = (13494415, 696240941) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 190 59 59 26 249 8 30 cML_o8 rIL_o8 918 28 0 13494415 696240941 = (13494415, 696240941) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 190 59 59 26 249 8 = (13494415, 696240941) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 59 + 249 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  exact hPK_o8_7
private theorem row_o8_ok : rowCheck win2.lo win2.hi 1 (win2.ones 8) = true := by
  change rowCheck 2101 2450 1 ⟨140, 190, 59, 59, 26, 8, 22412⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win2.h0: S=42, D=57, w=17, t=17, u=7, g=1, A=75
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem hMF_h0 : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_h0 : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 88 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 57 17 17 7 = (4356, 141988, 46772) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 42 17 17 7 58 0 0 = 54795 := by decide +kernel
private theorem hTR_h0 : triRankFastB 42 57 17 17 7 = 54795 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 57 17 17 7 74 1 9 cML_h0 rIL_h0 88 40 51 0 0 = (100644, 942206) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 57 17 17 7 74 1 9 cML_h0 rIL_h0 88 40 11 100644 942206 = (131336, 1938424) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 57 17 17 7 74 1 9 cML_h0 rIL_h0 88 11 0 131336 1938424 = (131336, 1938424) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 57 17 17 7 74 1 = (131336, 1938424) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 17 + 74 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win2.lo win2.hi 2 (win2.h0) = true := by
  change rowCheck 2101 2450 2 ⟨42, 57, 17, 17, 7, 1, 75⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win2.h1: S=100, D=136, w=43, t=43, u=18, g=15, A=143
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 341, 358, 374, 389, 403, 416, 428, 439, 449, 458, 466, 473, 479, 484, 488, 491, 493]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481]
private theorem hMF_h1 : cFastB 43 43 18 179 43 43 = 494 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 494 = 22 := by decide +kernel
private theorem hML_h1 : buildCMid 43 43 18 179 (nmin (136 + 1) 43) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 494 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 136 43 43 18 = (57057, 4471935, 1565961) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 100 43 43 18 80 57 0 = 571283 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 100 43 43 18 57 0 571283 = 1666728 := by decide +kernel
private theorem hTR_h1 : triRankFastB 100 136 43 43 18 = 1666728 := by
  apply triRankFastB_of_chunk
  rw [show 136 + 1 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 136 43 43 18 179 15 22 cML_h1 rIL_h1 494 40 182 0 0 = (615276, 11715909) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 136 43 43 18 179 15 22 cML_h1 rIL_h1 494 40 142 615276 11715909 = (2154372, 66940997) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 136 43 43 18 179 15 22 cML_h1 rIL_h1 494 40 102 2154372 66940997 = (2916132, 123354371) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 136 43 43 18 179 15 22 cML_h1 rIL_h1 494 40 62 2916132 123354371 = (3011576, 133511124) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 136 43 43 18 179 15 22 cML_h1 rIL_h1 494 40 22 3011576 133511124 = (3011576, 133511124) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 136 43 43 18 179 15 22 cML_h1 rIL_h1 494 22 0 3011576 133511124 = (3011576, 133511124) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 136 43 43 18 179 15 = (3011576, 133511124) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 43 + 179 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win2.lo win2.hi 2 (win2.h1) = true := by
  change rowCheck 2101 2450 2 ⟨100, 136, 43, 43, 18, 15, 143⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win2_ok : windowCheck win2 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
