import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win3.o0: S=86, D=117, w=36, t=35, u=15, g=0, A=16290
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
private theorem row_o0_ok : rowCheck win3.lo win3.hi 1 (win3.ones 0) = true := by
  change rowCheck 2451 2800 1 ⟨86, 117, 36, 35, 15, 0, 16290⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win3.o1: S=94, D=128, w=40, t=39, u=17, g=1, A=29662
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417]
private theorem hMF_o1 : cFastB 40 39 17 168 39 40 = 431 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 431 = 20 := by decide +kernel
private theorem hML_o1 : buildCMid 40 39 17 168 (nmin (128 + 1) 39) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 431 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 128 40 39 17 = (46999, 3460872, 1200499) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 94 40 39 17 80 49 0 = 524815 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 94 40 39 17 49 0 524815 = 1292209 := by decide +kernel
private theorem hTR_o1 : triRankFastB 94 128 40 39 17 = 1292209 := by
  apply triRankFastB_of_chunk
  rw [show 128 + 1 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 128 40 39 17 168 1 20 cML_o1 rIL_o1 431 40 168 0 0 = (649872, 3278002) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 128 40 39 17 168 1 20 cML_o1 rIL_o1 431 40 128 649872 3278002 = (2195369, 31847563) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 128 40 39 17 168 1 20 cML_o1 rIL_o1 431 40 88 2195369 31847563 = (3091269, 80526723) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 128 40 39 17 168 1 20 cML_o1 rIL_o1 431 40 48 3091269 80526723 = (3330769, 101813933) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 128 40 39 17 168 1 20 cML_o1 rIL_o1 431 40 8 3330769 101813933 = (3331375, 101887186) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 128 40 39 17 168 1 20 cML_o1 rIL_o1 431 8 0 3331375 101887186 = (3331375, 101887186) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 128 40 39 17 168 1 = (3331375, 101887186) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 40 + 168 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win3.lo win3.hi 1 (win3.ones 1) = true := by
  change rowCheck 2451 2800 1 ⟨94, 128, 40, 39, 17, 1, 29662⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win3.o2: S=104, D=142, w=44, t=42, u=19, g=2, A=38353
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 349, 367, 384, 400, 415, 429, 442, 454, 465, 475, 484, 492, 499, 505, 510, 514]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497]
private theorem hMF_o2 : cFastB 44 42 19 186 42 44 = 517 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 517 = 22 := by decide +kernel
private theorem hML_o2 : buildCMid 44 42 19 186 (nmin (142 + 1) 42) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 517 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 142 44 42 19 = (62621, 5108463, 1761454) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 104 44 42 19 80 63 0 = 557969 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 104 44 42 19 63 0 557969 = 1900054 := by decide +kernel
private theorem hTR_o2 : triRankFastB 104 142 44 42 19 = 1900054 := by
  apply triRankFastB_of_chunk
  rw [show 142 + 1 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 142 44 42 19 186 2 22 cML_o2 rIL_o2 517 40 190 0 0 = (728651, 4391546) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 142 44 42 19 186 2 22 cML_o2 rIL_o2 517 40 150 728651 4391546 = (2835174, 41834621) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 142 44 42 19 186 2 22 cML_o2 rIL_o2 517 40 110 2835174 41834621 = (4201074, 114105861) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 142 44 42 19 186 2 22 cML_o2 rIL_o2 517 40 70 4201074 114105861 = (4745898, 163061617) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 142 44 42 19 186 2 22 cML_o2 rIL_o2 517 40 30 4745898 163061617 = (4776673, 166768024) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 142 44 42 19 186 2 22 cML_o2 rIL_o2 517 30 0 4776673 166768024 = (4776673, 166768024) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 142 44 42 19 186 2 = (4776673, 166768024) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 44 + 186 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  exact hPK_o2_5
private theorem row_o2_ok : rowCheck win3.lo win3.hi 1 (win3.ones 2) = true := by
  change rowCheck 2451 2800 1 ⟨104, 142, 44, 42, 19, 2, 38353⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win3.o3: S=109, D=148, w=47, t=47, u=21, g=3, A=55490
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591, 593]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582]
private theorem hMF_o3 : cFastB 47 47 21 195 47 47 = 594 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 594 = 24 := by decide +kernel
private theorem hML_o3 : buildCMid 47 47 21 195 (nmin (148 + 1) 47) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 594 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 148 47 47 21 = (74547, 6362433, 2252393) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 109 47 47 21 80 69 0 = 635134 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 109 47 47 21 69 0 635134 = 2374630 := by decide +kernel
private theorem hTR_o3 : triRankFastB 109 148 47 47 21 = 2374630 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  exact hTR_o3_1
private theorem hPK_o3_0 : pluckerChunk 148 47 47 21 195 3 24 cML_o3 rIL_o3 594 40 202 0 0 = (758401, 5327642) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 148 47 47 21 195 3 24 cML_o3 rIL_o3 594 40 162 758401 5327642 = (3251230, 49170085) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 148 47 47 21 195 3 24 cML_o3 rIL_o3 594 40 122 3251230 49170085 = (4957604, 137418691) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 148 47 47 21 195 3 24 cML_o3 rIL_o3 594 40 82 4957604 137418691 = (5716093, 205162393) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 148 47 47 21 195 3 24 cML_o3 rIL_o3 594 40 42 5716093 205162393 = (5789789, 214055961) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 148 47 47 21 195 3 24 cML_o3 rIL_o3 594 40 2 5789789 214055961 = (5789789, 214055961) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 148 47 47 21 195 3 24 cML_o3 rIL_o3 594 2 0 5789789 214055961 = (5789789, 214055961) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 148 47 47 21 195 3 = (5789789, 214055961) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 47 + 195 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6
private theorem row_o3_ok : rowCheck win3.lo win3.hi 1 (win3.ones 3) = true := by
  change rowCheck 2451 2800 1 ⟨109, 148, 47, 47, 21, 3, 55490⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win3.o4: S=124, D=169, w=51, t=51, u=21, g=4, A=21426
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 472, 492, 511, 529, 546, 562, 577, 591, 604, 616, 627, 637, 646, 654, 661, 667, 672, 676, 679, 681]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672]
private theorem hMF_o4 : cFastB 51 51 21 220 51 51 = 682 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 682 = 26 := by decide +kernel
private theorem hML_o4 : buildCMid 51 51 21 220 (nmin (169 + 1) 51) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 682 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 169 51 51 21 = (98549, 9542885, 3209844) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 124 51 51 21 80 90 0 = 603596 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 124 51 51 21 80 10 603596 = 3556668 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 124 51 51 21 10 0 3556668 = 3582463 := by decide +kernel
private theorem hTR_o4 : triRankFastB 124 169 51 51 21 = 3582463 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 169 51 51 21 220 4 26 cML_o4 rIL_o4 682 40 231 0 0 = (877401, 7034823) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 169 51 51 21 220 4 26 cML_o4 rIL_o4 682 40 191 877401 7034823 = (4169059, 64417405) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 169 51 51 21 220 4 26 cML_o4 rIL_o4 682 40 151 4169059 64417405 = (6700751, 191571937) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 169 51 51 21 220 4 26 cML_o4 rIL_o4 682 40 111 6700751 191571937 = (8141791, 319930037) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 169 51 51 21 220 4 26 cML_o4 rIL_o4 682 40 71 8141791 319930037 = (8549460, 370656941) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 169 51 51 21 220 4 26 cML_o4 rIL_o4 682 40 31 8549460 370656941 = (8552950, 371205058) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 169 51 51 21 220 4 26 cML_o4 rIL_o4 682 31 0 8552950 371205058 = (8552950, 371205058) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 169 51 51 21 220 4 = (8552950, 371205058) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 51 + 220 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  exact hPK_o4_6
private theorem row_o4_ok : rowCheck win3.lo win3.hi 1 (win3.ones 4) = true := by
  change rowCheck 2451 2800 1 ⟨124, 169, 51, 51, 21, 4, 21426⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win3.o5: S=130, D=177, w=55, t=55, u=22, g=5, A=55879
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 551, 572, 592, 611, 629, 646, 662, 677, 691, 704, 716, 727, 737, 746, 754, 761, 767, 772, 776, 779, 781]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767]
private theorem hMF_o5 : cFastB 55 55 22 232 55 55 = 782 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 782 = 27 := by decide +kernel
private theorem hML_o5 : buildCMid 55 55 22 232 (nmin (177 + 1) 55) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 782 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 177 55 55 22 = (117691, 11979067, 4116816) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 130 55 55 22 80 98 0 = 672732 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 130 55 55 22 80 18 672732 = 4333980 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 130 55 55 22 18 0 4333980 = 4467645 := by decide +kernel
private theorem hTR_o5 : triRankFastB 130 177 55 55 22 = 4467645 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 177 55 55 22 232 5 27 cML_o5 rIL_o5 782 40 247 0 0 = (919051, 8285947) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 177 55 55 22 232 5 27 cML_o5 rIL_o5 782 40 207 919051 8285947 = (4747893, 74460909) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 177 55 55 22 232 5 27 cML_o5 rIL_o5 782 40 167 4747893 74460909 = (7905935, 226820772) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 177 55 55 22 232 5 27 cML_o5 rIL_o5 782 40 127 7905935 226820772 = (9815055, 393430432) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 177 55 55 22 232 5 27 cML_o5 rIL_o5 782 40 87 9815055 393430432 = (10500765, 478438053) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 177 55 55 22 232 5 27 cML_o5 rIL_o5 782 40 47 10500765 478438053 = (10528746, 482800436) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 177 55 55 22 232 5 27 cML_o5 rIL_o5 782 40 7 10528746 482800436 = (10528746, 482800436) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 177 55 55 22 232 5 27 cML_o5 rIL_o5 782 7 0 10528746 482800436 = (10528746, 482800436) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 177 55 55 22 232 5 = (10528746, 482800436) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 55 + 232 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win3.lo win3.hi 1 (win3.ones 5) = true := by
  change rowCheck 2451 2800 1 ⟨130, 177, 55, 55, 22, 5, 55879⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win3.o6: S=138, D=188, w=58, t=55, u=25, g=6, A=25288
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 584, 608, 631, 653, 674, 694, 713, 731, 748, 764, 779, 793, 806, 818, 829, 839, 848, 856, 863, 869, 874]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867]
private theorem hMF_o6 : cFastB 58 55 25 246 55 58 = 878 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 878 = 29 := by decide +kernel
private theorem hML_o6 : buildCMid 58 55 25 246 (nmin (188 + 1) 55) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 878 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 188 58 55 25 = (140646, 15181704, 5221429) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 138 58 55 25 80 109 0 = 695920 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 138 58 55 25 80 29 695920 = 5147984 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 138 58 55 25 29 0 5147984 = 5672794 := by decide +kernel
private theorem hTR_o6 : triRankFastB 138 188 58 55 25 = 5672794 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 188 58 55 25 246 6 29 cML_o6 rIL_o6 878 40 264 0 0 = (978551, 9798388) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 188 58 55 25 246 6 29 cML_o6 rIL_o6 878 40 224 978551 9798388 = (5432150, 87165995) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 188 58 55 25 246 6 29 cML_o6 rIL_o6 878 40 184 5432150 87165995 = (9363831, 272242950) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 188 58 55 25 246 6 29 cML_o6 rIL_o6 878 40 144 9363831 272242950 = (11894871, 490507110) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 188 58 55 25 246 6 29 cML_o6 rIL_o6 878 40 104 11894871 490507110 = (13026957, 630882430) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 188 58 55 25 246 6 29 cML_o6 rIL_o6 878 40 64 13026957 630882430 = (13152257, 650496273) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 188 58 55 25 246 6 29 cML_o6 rIL_o6 878 40 24 13152257 650496273 = (13152257, 650496273) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 188 58 55 25 246 6 29 cML_o6 rIL_o6 878 24 0 13152257 650496273 = (13152257, 650496273) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 188 58 55 25 246 6 = (13152257, 650496273) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 58 + 246 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win3.lo win3.hi 1 (win3.ones 6) = true := by
  change rowCheck 2451 2800 1 ⟨138, 188, 58, 55, 25, 6, 25288⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win3.o7: S=140, D=190, w=61, t=61, u=26, g=7, A=53514
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 647, 672, 696, 719, 741, 762, 782, 801, 819, 836, 852, 867, 881, 894, 906, 917, 927, 936, 944, 951, 957, 962, 966, 969, 971]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940]
private theorem hMF_o7 : cFastB 61 61 26 251 61 61 = 972 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 972 = 31 := by decide +kernel
private theorem hML_o7 : buildCMid 61 61 26 251 (nmin (190 + 1) 61) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 972 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 190 61 61 26 = (156006, 17117730, 6096600) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 140 61 61 26 80 111 0 = 806556 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 140 61 61 26 80 31 806556 = 5724656 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 140 61 61 26 31 0 5724656 = 6363521 := by decide +kernel
private theorem hTR_o7 : triRankFastB 140 190 61 61 26 = 6363521 := by
  apply triRankFastB_of_chunk
  rw [show 190 + 1 = 80 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 111 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 190 61 61 26 251 7 31 cML_o7 rIL_o7 972 40 272 0 0 = (984501, 10842228) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 190 61 61 26 251 7 31 cML_o7 rIL_o7 972 40 232 984501 10842228 = (5740595, 94672768) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 190 61 61 26 251 7 31 cML_o7 rIL_o7 972 40 192 5740595 94672768 = (10163560, 296712642) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 190 61 61 26 251 7 31 cML_o7 rIL_o7 972 40 152 10163560 296712642 = (13040600, 540498522) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 190 61 61 26 251 7 31 cML_o7 rIL_o7 972 40 112 13040600 540498522 = (14367330, 703332341) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 190 61 61 26 251 7 31 cML_o7 rIL_o7 972 40 72 14367330 703332341 = (14537058, 729788306) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 190 61 61 26 251 7 31 cML_o7 rIL_o7 972 40 32 14537058 729788306 = (14537058, 729788306) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 190 61 61 26 251 7 31 cML_o7 rIL_o7 972 32 0 14537058 729788306 = (14537058, 729788306) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 190 61 61 26 251 7 = (14537058, 729788306) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 61 + 251 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  exact hPK_o7_7
private theorem row_o7_ok : rowCheck win3.lo win3.hi 1 (win3.ones 7) = true := by
  change rowCheck 2451 2800 1 ⟨140, 190, 61, 61, 26, 7, 53514⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win3.o8: S=148, D=200, w=64, t=64, u=28, g=8, A=19580
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 695, 722, 748, 773, 797, 820, 842, 863, 883, 902, 920, 937, 953, 968, 982, 995, 1007, 1018, 1028, 1037, 1045, 1052, 1058, 1063, 1067, 1070, 1072]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048]
private theorem hMF_o8 : cFastB 64 64 28 264 64 64 = 1073 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1073 = 32 := by decide +kernel
private theorem hML_o8 : buildCMid 64 64 28 264 (nmin (200 + 1) 64) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1073 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 200 64 64 28 = (181337, 20936376, 7457930) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 148 64 64 28 80 121 0 = 861062 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 148 64 64 28 80 41 861062 = 6452113 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 148 64 64 28 41 0 6452113 = 7865863 := by decide +kernel
private theorem hTR_o8 : triRankFastB 148 200 64 64 28 = 7865863 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 200 64 64 28 264 8 32 cML_o8 rIL_o8 1073 40 288 0 0 = (1038051, 12467880) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 200 64 64 28 264 8 32 cML_o8 rIL_o8 1073 40 248 1038051 12467880 = (6359949, 107881025) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 200 64 64 28 264 8 32 cML_o8 rIL_o8 1073 40 208 6359949 107881025 = (11666493, 343721271) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 200 64 64 28 264 8 32 cML_o8 rIL_o8 1073 40 168 11666493 343721271 = (15272433, 644641111) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 200 64 64 28 264 8 32 cML_o8 rIL_o8 1073 40 128 15272433 644641111 = (17161829, 875261609) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 200 64 64 28 264 8 32 cML_o8 rIL_o8 1073 40 88 17161829 875261609 = (17564419, 938445140) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 200 64 64 28 264 8 32 cML_o8 rIL_o8 1073 40 48 17564419 938445140 = (17564704, 938500474) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 200 64 64 28 264 8 32 cML_o8 rIL_o8 1073 40 8 17564704 938500474 = (17564704, 938500474) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 200 64 64 28 264 8 32 cML_o8 rIL_o8 1073 8 0 17564704 938500474 = (17564704, 938500474) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 200 64 64 28 264 8 = (17564704, 938500474) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 64 + 264 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win3.lo win3.hi 1 (win3.ones 8) = true := by
  change rowCheck 2451 2800 1 ⟨148, 200, 64, 64, 28, 8, 19580⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win3.h0: S=39, D=53, w=16, t=16, u=7, g=1, A=68
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 59, 65, 70, 74, 77, 79]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem hMF_h0 : cFastB 16 16 7 69 16 16 = 80 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 80 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 16 16 7 69 (nmin (53 + 1) 16) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 80 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 53 16 16 7 = (3680, 111700, 37376) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 39 16 16 7 54 0 0 = 42883 := by decide +kernel
private theorem hTR_h0 : triRankFastB 39 53 16 16 7 = 42883 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 53 16 16 7 69 1 8 cML_h0 rIL_h0 80 40 45 0 0 = (83691, 804213) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 53 16 16 7 69 1 8 cML_h0 rIL_h0 80 40 5 83691 804213 = (102851, 1417587) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 53 16 16 7 69 1 8 cML_h0 rIL_h0 80 5 0 102851 1417587 = (102851, 1417587) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 53 16 16 7 69 1 = (102851, 1417587) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 16 + 69 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win3.lo win3.hi 2 (win3.h0) = true := by
  change rowCheck 2451 2800 2 ⟨39, 53, 16, 16, 7, 1, 68⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win3.h1: S=104, D=141, w=44, t=43, u=19, g=16, A=152
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 349, 367, 384, 400, 415, 429, 442, 454, 465, 475, 484, 492, 499, 505, 510, 514, 517]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492]
private theorem hMF_h1 : cFastB 44 43 19 185 43 44 = 519 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 519 = 22 := by decide +kernel
private theorem hML_h1 : buildCMid 44 43 19 185 (nmin (141 + 1) 43) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 519 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 141 44 43 19 = (62302, 5053265, 1755148) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 104 44 43 19 80 62 0 = 582444 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 104 44 43 19 62 0 582444 = 1904788 := by decide +kernel
private theorem hTR_h1 : triRankFastB 104 141 44 43 19 = 1904788 := by
  apply triRankFastB_of_chunk
  rw [show 141 + 1 = 80 + 62 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 141 44 43 19 185 16 22 cML_h1 rIL_h1 519 40 189 0 0 = (639401, 12810075) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 141 44 43 19 185 16 22 cML_h1 rIL_h1 519 40 149 639401 12810075 = (2338207, 74467193) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 141 44 43 19 185 16 22 cML_h1 rIL_h1 519 40 109 2338207 74467193 = (3228867, 140872533) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 141 44 43 19 185 16 22 cML_h1 rIL_h1 519 40 69 3228867 140872533 = (3376227, 156734716) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 141 44 43 19 185 16 22 cML_h1 rIL_h1 519 40 29 3376227 156734716 = (3376227, 156734716) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 141 44 43 19 185 16 22 cML_h1 rIL_h1 519 29 0 3376227 156734716 = (3376227, 156734716) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 141 44 43 19 185 16 = (3376227, 156734716) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 44 + 185 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win3.lo win3.hi 2 (win3.h1) = true := by
  change rowCheck 2451 2800 2 ⟨104, 141, 44, 43, 19, 16, 152⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win3_ok : windowCheck win3 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
