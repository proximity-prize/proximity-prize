import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win4.o0: S=86, D=117, w=36, t=35, u=15, g=0, A=18265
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
private theorem row_o0_ok : rowCheck win4.lo win4.hi 1 (win4.ones 0) = true := by
  change rowCheck 2801 3050 1 ⟨86, 117, 36, 35, 15, 0, 18265⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win4.o1: S=95, D=129, w=40, t=40, u=17, g=1, A=32538
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417]
private theorem hMF_o1 : cFastB 40 40 17 169 40 40 = 432 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 432 = 20 := by decide +kernel
private theorem hML_o1 : buildCMid 40 40 17 169 (nmin (129 + 1) 40) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 432 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 129 40 40 17 = (47520, 3524076, 1215402) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 95 40 40 17 80 50 0 = 526272 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 95 40 40 17 50 0 526272 = 1326516 := by decide +kernel
private theorem hTR_o1 : triRankFastB 95 129 40 40 17 = 1326516 := by
  apply triRankFastB_of_chunk
  rw [show 129 + 1 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 129 40 40 17 169 1 20 cML_o1 rIL_o1 432 40 169 0 0 = (655809, 3307591) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 129 40 40 17 169 1 20 cML_o1 rIL_o1 432 40 129 655809 3307591 = (2222140, 32221094) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 129 40 40 17 169 1 20 cML_o1 rIL_o1 432 40 89 2222140 32221094 = (3137940, 81963934) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 129 40 40 17 169 1 20 cML_o1 rIL_o1 432 40 49 3137940 81963934 = (3392116, 104608204) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 129 40 40 17 169 1 20 cML_o1 rIL_o1 432 40 9 3392116 104608204 = (3393120, 104729413) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 129 40 40 17 169 1 20 cML_o1 rIL_o1 432 9 0 3393120 104729413 = (3393120, 104729413) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 129 40 40 17 169 1 = (3393120, 104729413) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 40 + 169 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win4.lo win4.hi 1 (win4.ones 1) = true := by
  change rowCheck 2801 3050 1 ⟨95, 129, 40, 40, 17, 1, 32538⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win4.o2: S=106, D=144, w=45, t=43, u=19, g=2, A=51494
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520]
private theorem hMF_o2 : cFastB 45 43 19 189 43 45 = 537 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 537 = 23 := by decide +kernel
private theorem hML_o2 : buildCMid 45 43 19 189 (nmin (144 + 1) 43) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 537 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 144 45 43 19 = (65848, 5453192, 1889671) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 106 45 43 19 80 65 0 = 584765 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 106 45 43 19 65 0 584765 = 2047031 := by decide +kernel
private theorem hTR_o2 : triRankFastB 106 144 45 43 19 = 2047031 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 144 45 43 19 189 2 23 cML_o2 rIL_o2 537 40 194 0 0 = (740551, 4462624) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 144 45 43 19 189 2 23 cML_o2 rIL_o2 537 40 154 740551 4462624 = (2964330, 42879314) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 144 45 43 19 189 2 23 cML_o2 rIL_o2 537 40 114 2964330 42879314 = (4438267, 119406658) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 144 45 43 19 189 2 23 cML_o2 rIL_o2 537 40 74 4438267 119406658 = (5057188, 174595607) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 144 45 43 19 189 2 23 cML_o2 rIL_o2 537 40 34 5057188 174595607 = (5102646, 180051264) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 144 45 43 19 189 2 23 cML_o2 rIL_o2 537 34 0 5102646 180051264 = (5102646, 180051264) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 144 45 43 19 189 2 = (5102646, 180051264) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 45 + 189 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  exact hPK_o2_5
private theorem row_o2_ok : rowCheck win4.lo win4.hi 1 (win4.ones 2) = true := by
  change rowCheck 2801 3050 1 ⟨106, 144, 45, 43, 19, 2, 51494⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win4.o3: S=116, D=158, w=50, t=47, u=21, g=3, A=27073
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 450, 470, 489, 507, 524, 540, 555, 569, 582, 594, 605, 615, 624, 632, 639, 645, 650]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632]
private theorem hMF_o3 : cFastB 50 47 21 208 47 50 = 654 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 654 = 25 := by decide +kernel
private theorem hML_o3 : buildCMid 50 47 21 208 (nmin (158 + 1) 47) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 654 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 158 50 47 21 = (87778, 7985850, 2793639) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 116 50 47 21 80 79 0 = 640979 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 116 50 47 21 79 0 640979 = 2968772 := by decide +kernel
private theorem hTR_o3 : triRankFastB 116 158 50 47 21 = 2968772 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  exact hTR_o3_1
private theorem hPK_o3_0 : pluckerChunk 158 50 47 21 208 3 25 cML_o3 rIL_o3 654 40 218 0 0 = (817901, 5742532) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 158 50 47 21 208 3 25 cML_o3 rIL_o3 654 40 178 817901 5742532 = (3767081, 54302121) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 158 50 47 21 208 3 25 cML_o3 rIL_o3 654 40 138 3767081 54302121 = (5947515, 161498060) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 158 50 47 21 208 3 25 cML_o3 rIL_o3 654 40 98 5947515 161498060 = (7081954, 260831349) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 158 50 47 21 208 3 25 cML_o3 rIL_o3 654 40 58 7081954 260831349 = (7302794, 287548956) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 158 50 47 21 208 3 25 cML_o3 rIL_o3 654 40 18 7302794 287548956 = (7302794, 287548956) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 158 50 47 21 208 3 25 cML_o3 rIL_o3 654 18 0 7302794 287548956 = (7302794, 287548956) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 158 50 47 21 208 3 = (7302794, 287548956) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 50 + 208 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6
private theorem row_o3_ok : rowCheck win4.lo win4.hi 1 (win4.ones 3) = true := by
  change rowCheck 2801 3050 1 ⟨116, 158, 50, 47, 21, 3, 27073⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win4.o4: S=128, D=174, w=54, t=51, u=22, g=4, A=24943
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 528, 549, 569, 588, 606, 623, 639, 654, 668, 681, 693, 704, 714, 723, 731, 738, 744, 749]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726]
private theorem hMF_o4 : cFastB 54 51 22 228 51 54 = 753 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 753 = 27 := by decide +kernel
private theorem hML_o4 : buildCMid 54 51 22 228 (nmin (174 + 1) 51) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 753 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 174 54 51 22 = (111598, 11155075, 3827707) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 128 54 51 22 80 95 0 = 662328 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 128 54 51 22 80 15 662328 = 4106971 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 128 54 51 22 15 0 4106971 = 4186871 := by decide +kernel
private theorem hTR_o4 : triRankFastB 128 174 54 51 22 = 4186871 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 174 54 51 22 228 4 27 cML_o4 rIL_o4 753 40 242 0 0 = (907151, 7272018) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 174 54 51 22 228 4 27 cML_o4 rIL_o4 753 40 202 907151 7272018 = (4593189, 67579703) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 174 54 51 22 228 4 27 cML_o4 rIL_o4 753 40 162 4593189 67579703 = (7588382, 209506210) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 174 54 51 22 228 4 27 cML_o4 rIL_o4 753 40 122 7588382 209506210 = (9380642, 364266310) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 174 54 51 22 228 4 27 cML_o4 rIL_o4 753 40 82 9380642 364266310 = (10001177, 440431466) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 174 54 51 22 228 4 27 cML_o4 rIL_o4 753 40 42 10001177 440431466 = (10022173, 443674859) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 174 54 51 22 228 4 27 cML_o4 rIL_o4 753 40 2 10022173 443674859 = (10022173, 443674859) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 174 54 51 22 228 4 27 cML_o4 rIL_o4 753 2 0 10022173 443674859 = (10022173, 443674859) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 174 54 51 22 228 4 = (10022173, 443674859) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 54 + 228 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win4.lo win4.hi 1 (win4.ones 4) = true := by
  change rowCheck 2801 3050 1 ⟨128, 174, 54, 51, 22, 4, 24943⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win4.o5: S=134, D=182, w=56, t=56, u=23, g=5, A=95539
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 563, 585, 606, 626, 645, 663, 680, 696, 711, 725, 738, 750, 761, 771, 780, 788, 795, 801, 806, 810, 813, 815]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796]
private theorem hMF_o5 : cFastB 56 56 23 238 56 56 = 816 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 816 = 28 := by decide +kernel
private theorem hML_o5 : buildCMid 56 56 23 238 (nmin (182 + 1) 56) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 816 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 182 56 56 23 = (126480, 13221580, 4521820) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 134 56 56 23 80 103 0 = 683725 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 134 56 56 23 80 23 683725 = 4701881 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 134 56 56 23 23 0 4701881 = 4972131 := by decide +kernel
private theorem hTR_o5 : triRankFastB 134 182 56 56 23 = 4972131 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 182 56 56 23 238 5 28 cML_o5 rIL_o5 816 40 254 0 0 = (948801, 8552892) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 182 56 56 23 238 5 28 cML_o5 rIL_o5 816 40 214 948801 8552892 = (5044536, 77582219) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 182 56 56 23 238 5 28 cML_o5 rIL_o5 816 40 174 5044536 77582219 = (8526442, 241572676) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 182 56 56 23 238 5 28 cML_o5 rIL_o5 816 40 134 8526442 241572676 = (10706322, 429439156) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 182 56 56 23 238 5 28 cML_o5 rIL_o5 816 40 94 10706322 429439156 = (11594216, 539076404) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 182 56 56 23 238 5 28 cML_o5 rIL_o5 816 40 54 11594216 539076404 = (11660052, 549313146) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 182 56 56 23 238 5 28 cML_o5 rIL_o5 816 40 14 11660052 549313146 = (11660052, 549313146) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 182 56 56 23 238 5 28 cML_o5 rIL_o5 816 14 0 11660052 549313146 = (11660052, 549313146) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 182 56 56 23 238 5 = (11660052, 549313146) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 56 + 238 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win4.lo win4.hi 1 (win4.ones 5) = true := by
  change rowCheck 2801 3050 1 ⟨134, 182, 56, 56, 23, 5, 95539⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win4.o6: S=144, D=196, w=60, t=57, u=26, g=6, A=28780
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 620, 645, 669, 692, 714, 735, 755, 774, 792, 809, 825, 840, 854, 867, 879, 890, 900, 909, 917, 924, 930, 935]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929]
private theorem hMF_o6 : cFastB 60 57 26 256 57 60 = 939 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 939 = 30 := by decide +kernel
private theorem hML_o6 : buildCMid 60 57 26 256 (nmin (196 + 1) 57) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 939 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 196 60 57 26 = (156985, 17650550, 6035988) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 144 60 57 26 80 117 0 = 707845 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 144 60 57 26 80 37 707845 = 5577034 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 144 60 57 26 37 0 5577034 = 6621609 := by decide +kernel
private theorem hTR_o6 : triRankFastB 144 196 60 57 26 = 6621609 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 196 60 57 26 256 6 30 cML_o6 rIL_o6 939 40 276 0 0 = (1026151, 10273100) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 196 60 57 26 256 6 30 cML_o6 rIL_o6 939 40 236 1026151 10273100 = (5923932, 92334048) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 196 60 57 26 256 6 30 cML_o6 rIL_o6 939 40 196 5923932 92334048 = (10472286, 297167870) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 196 60 57 26 256 6 30 cML_o6 rIL_o6 939 40 156 10472286 297167870 = (13526666, 554275670) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 196 60 57 26 256 6 30 cML_o6 rIL_o6 939 40 116 13526666 554275670 = (15079266, 744552054) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 196 60 57 26 256 6 30 cML_o6 rIL_o6 939 40 76 15079266 744552054 = (15369856, 790038472) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 196 60 57 26 256 6 30 cML_o6 rIL_o6 939 40 36 15369856 790038472 = (15369856, 790038472) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 196 60 57 26 256 6 30 cML_o6 rIL_o6 939 36 0 15369856 790038472 = (15369856, 790038472) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 196 60 57 26 256 6 = (15369856, 790038472) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 60 + 256 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win4.lo win4.hi 1 (win4.ones 6) = true := by
  change rowCheck 2801 3050 1 ⟨144, 196, 60, 57, 26, 6, 28780⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win4.o7: S=148, D=201, w=62, t=62, u=27, g=7, A=77944
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 657, 683, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005, 1007]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005]
private theorem hMF_o7 : cFastB 62 62 27 263 62 62 = 1008 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1008 = 31 := by decide +kernel
private theorem hML_o7 : buildCMid 62 62 27 263 (nmin (201 + 1) 62) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1008 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 201 62 62 27 = (172368, 19907412, 6870990) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 148 62 62 27 80 122 0 = 755882 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 148 62 62 27 80 42 755882 = 5989776 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 148 62 62 27 42 0 5989776 = 7474833 := by decide +kernel
private theorem hTR_o7 : triRankFastB 148 201 62 62 27 = 7474833 := by
  apply triRankFastB_of_chunk
  rw [show 201 + 1 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 201 62 62 27 263 7 31 cML_o7 rIL_o7 1008 40 285 0 0 = (1049951, 11560407) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 201 62 62 27 263 7 31 cML_o7 rIL_o7 1008 40 245 1049951 11560407 = (6274470, 101997832) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 201 62 62 27 263 7 31 cML_o7 rIL_o7 1008 40 205 6274470 101997832 = (11329913, 327802711) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 201 62 62 27 263 7 31 cML_o7 rIL_o7 1008 40 165 11329913 327802711 = (14785233, 617218791) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 201 62 62 27 263 7 31 cML_o7 rIL_o7 1008 40 125 14785233 617218791 = (16627834, 842771360) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 201 62 62 27 263 7 31 cML_o7 rIL_o7 1008 40 85 16627834 842771360 = (17045924, 908564497) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 201 62 62 27 263 7 31 cML_o7 rIL_o7 1008 40 45 17045924 908564497 = (17046618, 908698690) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 201 62 62 27 263 7 31 cML_o7 rIL_o7 1008 40 5 17046618 908698690 = (17046618, 908698690) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 201 62 62 27 263 7 31 cML_o7 rIL_o7 1008 5 0 17046618 908698690 = (17046618, 908698690) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 201 62 62 27 263 7 = (17046618, 908698690) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 62 + 263 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win4.lo win4.hi 1 (win4.ones 7) = true := by
  change rowCheck 2801 3050 1 ⟨148, 201, 62, 62, 27, 7, 77944⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win4.o8: S=158, D=215, w=66, t=66, u=28, g=8, A=26571
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 696, 725, 753, 780, 806, 831, 855, 878, 900, 921, 941, 960, 978, 995, 1011, 1026, 1040, 1053, 1065, 1076, 1086, 1095, 1103, 1110, 1116, 1121, 1125, 1128, 1130]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117]
private theorem hMF_o8 : cFastB 66 66 28 281 66 66 = 1131 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1131 = 33 := by decide +kernel
private theorem hML_o8 : buildCMid 66 66 28 281 (nmin (215 + 1) 66) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1131 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 215 66 66 28 = (206973, 25553437, 8762321) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 158 66 66 28 80 136 0 = 771730 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 158 66 66 28 80 56 771730 = 6463369 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 158 66 66 28 56 0 6463369 = 9562011 := by decide +kernel
private theorem hTR_o8 : triRankFastB 158 215 66 66 28 = 9562011 := by
  apply triRankFastB_of_chunk
  rw [show 215 + 1 = 80 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 136 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 215 66 66 28 281 8 33 cML_o8 rIL_o8 1131 40 307 0 0 = (1127301, 13536465) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 215 66 66 28 281 8 33 cML_o8 rIL_o8 1131 40 267 1127301 13536465 = (7106406, 118411664) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 215 66 66 28 281 8 33 cML_o8 rIL_o8 1131 40 227 7106406 118411664 = (13417216, 388145840) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 215 66 66 28 281 8 33 cML_o8 rIL_o8 1131 40 187 13417216 388145840 = (17944396, 757778440) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 215 66 66 28 281 8 33 cML_o8 rIL_o8 1131 40 147 17944396 757778440 = (20661976, 1086044640) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 215 66 66 28 281 8 33 cML_o8 rIL_o8 1131 40 107 20661976 1086044640 = (21629126, 1238627579) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 215 66 66 28 281 8 33 cML_o8 rIL_o8 1131 40 67 21629126 1238627579 = (21675316, 1247439723) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 215 66 66 28 281 8 33 cML_o8 rIL_o8 1131 40 27 21675316 1247439723 = (21675316, 1247439723) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 215 66 66 28 281 8 33 cML_o8 rIL_o8 1131 27 0 21675316 1247439723 = (21675316, 1247439723) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 215 66 66 28 281 8 = (21675316, 1247439723) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 66 + 281 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win4.lo win4.hi 1 (win4.ones 8) = true := by
  change rowCheck 2801 3050 1 ⟨158, 215, 66, 66, 28, 8, 26571⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win4.h0: S=38, D=52, w=15, t=15, u=6, g=1, A=64
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_h0 : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 70 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 38 15 15 6 53 0 0 = 36134 := by decide +kernel
private theorem hTR_h0 : triRankFastB 38 52 15 15 6 = 36134 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 52 15 15 6 67 1 8 cML_h0 rIL_h0 70 40 42 0 0 = (72541, 728160) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 52 15 15 6 67 1 8 cML_h0 rIL_h0 70 40 2 72541 728160 = (86716, 1191345) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 52 15 15 6 67 1 8 cML_h0 rIL_h0 70 2 0 86716 1191345 = (86716, 1191345) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 52 15 15 6 67 1 = (86716, 1191345) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 15 + 67 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win4.lo win4.hi 2 (win4.h0) = true := by
  change rowCheck 2801 3050 2 ⟨38, 52, 15, 15, 6, 1, 64⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win4.h1: S=106, D=144, w=45, t=45, u=19, g=16, A=152
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537, 539]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522]
private theorem hMF_h1 : cFastB 45 45 19 189 45 45 = 540 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 540 = 23 := by decide +kernel
private theorem hML_h1 : buildCMid 45 45 19 189 (nmin (144 + 1) 45) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 540 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 144 45 45 19 = (66150, 5481630, 1903160) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 106 45 45 19 80 65 0 = 588904 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 106 45 45 19 65 0 588904 = 2054384 := by decide +kernel
private theorem hTR_h1 : triRankFastB 106 144 45 45 19 = 2054384 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 144 45 45 19 189 16 23 cML_h1 rIL_h1 540 40 194 0 0 = (657251, 13166592) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 144 45 45 19 189 16 23 cML_h1 rIL_h1 540 40 154 657251 13166592 = (2486494, 78367166) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 144 45 45 19 189 16 23 cML_h1 rIL_h1 540 40 114 2486494 78367166 = (3486774, 152216526) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 144 45 45 19 189 16 23 cML_h1 rIL_h1 540 40 74 3486774 152216526 = (3686007, 173664882) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 144 45 45 19 189 16 23 cML_h1 rIL_h1 540 40 34 3686007 173664882 = (3686007, 173664882) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 144 45 45 19 189 16 23 cML_h1 rIL_h1 540 34 0 3686007 173664882 = (3686007, 173664882) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 144 45 45 19 189 16 = (3686007, 173664882) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 45 + 189 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win4.lo win4.hi 2 (win4.h1) = true := by
  change rowCheck 2801 3050 2 ⟨106, 144, 45, 45, 19, 16, 152⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win4_ok : windowCheck win4 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
