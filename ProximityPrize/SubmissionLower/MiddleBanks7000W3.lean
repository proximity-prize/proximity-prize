import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win3.o0: S=101, D=137, w=43, t=42, u=19, g=0, A=26900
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
private theorem row_o0_ok : rowCheck win3.lo win3.hi 1 (win3.ones 0) = true := by
  change rowCheck 1501 1750 1 ⟨101, 137, 43, 42, 19, 0, 26900⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win3.o1: S=109, D=148, w=46, t=45, u=20, g=1, A=76106
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549]
private theorem hMF_o1 : cFastB 46 45 20 194 45 46 = 566 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 566 = 23 := by decide +kernel
private theorem hML_o1 : buildCMid 46 45 20 194 (nmin (148 + 1) 45) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 566 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 148 46 45 20 = (71339, 6070706, 2103620) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 109 46 45 20 80 69 0 = 599249 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 109 46 45 20 69 0 599249 = 2281893 := by decide +kernel
private theorem hTR_o1 : triRankFastB 109 148 46 45 20 = 2281893 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 148 46 45 20 194 1 23 cML_o1 rIL_o1 566 40 200 0 0 = (770301, 3870018) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 148 46 45 20 194 1 23 cML_o1 rIL_o1 566 40 160 770301 3870018 = (3231262, 40839645) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 148 46 45 20 194 1 23 cML_o1 rIL_o1 566 40 120 3231262 40839645 = (4951061, 123660516) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 148 46 45 20 194 1 23 cML_o1 rIL_o1 566 40 80 4951061 123660516 = (5766531, 193817320) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 148 46 45 20 194 1 23 cML_o1 rIL_o1 566 40 40 5766531 193817320 = (5872243, 206269121) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 148 46 45 20 194 1 23 cML_o1 rIL_o1 566 40 0 5872243 206269121 = (5872243, 206269121) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 148 46 45 20 194 1 = (5872243, 206269121) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 46 + 194 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win3.lo win3.hi 1 (win3.ones 1) = true := by
  change rowCheck 1501 1750 1 ⟨109, 148, 46, 45, 20, 1, 76106⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win3.o2: S=116, D=157, w=50, t=50, u=21, g=2, A=26900
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 450, 470, 489, 507, 524, 540, 555, 569, 582, 594, 605, 615, 624, 632, 639, 645, 650, 654, 657, 659]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641]
private theorem hMF_o2 : cFastB 50 50 21 207 50 50 = 660 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 660 = 25 := by decide +kernel
private theorem hML_o2 : buildCMid 50 50 21 207 (nmin (157 + 1) 50) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 660 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 157 50 50 21 = (87780, 7949975, 2804637) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 116 50 50 21 80 78 0 = 674125 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 116 50 50 21 78 0 674125 = 2986275 := by decide +kernel
private theorem hTR_o2 : triRankFastB 116 157 50 50 21 = 2986275 := by
  apply triRankFastB_of_chunk
  rw [show 157 + 1 = 80 + 78 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 157 50 50 21 207 2 25 cML_o2 rIL_o2 660 40 217 0 0 = (817901, 4924631) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 157 50 50 21 207 2 25 cML_o2 rIL_o2 660 40 177 817901 4924631 = (3800063, 49398358) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 157 50 50 21 207 2 25 cML_o2 rIL_o2 660 40 137 3800063 49398358 = (6040413, 153484466) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 157 50 50 21 207 2 25 cML_o2 rIL_o2 660 40 97 6040413 153484466 = (7226091, 254110010) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 157 50 50 21 207 2 25 cML_o2 rIL_o2 660 40 57 7226091 254110010 = (7476231, 283785886) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 157 50 50 21 207 2 25 cML_o2 rIL_o2 660 40 17 7476231 283785886 = (7476250, 283788827) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 157 50 50 21 207 2 25 cML_o2 rIL_o2 660 17 0 7476250 283788827 = (7476250, 283788827) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 157 50 50 21 207 2 = (7476250, 283788827) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 50 + 207 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win3.lo win3.hi 1 (win3.ones 2) = true := by
  change rowCheck 1501 1750 1 ⟨116, 157, 50, 50, 21, 2, 26900⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win3.o3: S=128, D=174, w=54, t=51, u=22, g=3, A=67713
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 528, 549, 569, 588, 606, 623, 639, 654, 668, 681, 693, 704, 714, 723, 731, 738, 744, 749]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738]
private theorem hMF_o3 : cFastB 54 51 22 228 51 54 = 753 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 753 = 27 := by decide +kernel
private theorem hML_o3 : buildCMid 54 51 22 228 (nmin (174 + 1) 51) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 753 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 174 54 51 22 = (111598, 11155075, 3827707) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 128 54 51 22 80 95 0 = 662328 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 128 54 51 22 80 15 662328 = 4106971 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 128 54 51 22 15 0 4106971 = 4186871 := by decide +kernel
private theorem hTR_o3 : triRankFastB 128 174 54 51 22 = 4186871 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 174 54 51 22 228 3 27 cML_o3 rIL_o3 753 40 242 0 0 = (913101, 6406356) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 174 54 51 22 228 3 27 cML_o3 rIL_o3 753 40 202 913101 6406356 = (4637208, 62365285) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 174 54 51 22 228 3 27 cML_o3 rIL_o3 753 40 162 4637208 62365285 = (7699541, 200681608) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 174 54 51 22 228 3 27 cML_o3 rIL_o3 753 40 122 7699541 200681608 = (9560321, 357169548) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 174 54 51 22 228 3 27 cML_o3 rIL_o3 753 40 82 9560321 357169548 = (10242956, 439577576) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 174 54 51 22 228 3 27 cML_o3 rIL_o3 753 40 42 10242956 439577576 = (10274426, 444368986) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 174 54 51 22 228 3 27 cML_o3 rIL_o3 753 40 2 10274426 444368986 = (10274426, 444368986) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 174 54 51 22 228 3 27 cML_o3 rIL_o3 753 2 0 10274426 444368986 = (10274426, 444368986) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 174 54 51 22 228 3 = (10274426, 444368986) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 54 + 228 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win3.lo win3.hi 1 (win3.ones 3) = true := by
  change rowCheck 1501 1750 1 ⟨128, 174, 54, 51, 22, 3, 67713⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win3.o4: S=128, D=174, w=54, t=54, u=24, g=4, A=10061
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 499, 522, 544, 565, 585, 604, 622, 639, 655, 670, 684, 697, 709, 720, 730, 739, 747, 754, 760, 765, 769, 772, 774]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754]
private theorem hMF_o4 : cFastB 54 54 24 228 54 54 = 775 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 775 = 27 := by decide +kernel
private theorem hML_o4 : buildCMid 54 54 24 228 (nmin (174 + 1) 54) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 775 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 174 54 54 24 = (114700, 11476200, 3986200) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 128 54 54 24 80 95 0 = 683856 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 128 54 54 24 80 15 683856 = 4215870 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 128 54 54 24 15 0 4215870 = 4295770 := by decide +kernel
private theorem hTR_o4 : triRankFastB 128 174 54 54 24 = 4295770 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 174 54 54 24 228 4 27 cML_o4 rIL_o4 775 40 242 0 0 = (907151, 7272018) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 174 54 54 24 228 4 27 cML_o4 rIL_o4 775 40 202 907151 7272018 = (4681261, 67886687) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 174 54 54 24 228 4 27 cML_o4 rIL_o4 775 40 162 4681261 67886687 = (7778899, 212546850) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 174 54 54 24 228 4 27 cML_o4 rIL_o4 775 40 122 7778899 212546850 = (9639319, 371849310) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 174 54 54 24 228 4 27 cML_o4 rIL_o4 775 40 82 9639319 371849310 = (10292814, 451615934) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 174 54 54 24 228 4 27 cML_o4 rIL_o4 775 40 42 10292814 451615934 = (10317159, 455357364) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 174 54 54 24 228 4 27 cML_o4 rIL_o4 775 40 2 10317159 455357364 = (10317159, 455357364) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 174 54 54 24 228 4 27 cML_o4 rIL_o4 775 2 0 10317159 455357364 = (10317159, 455357364) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 174 54 54 24 228 4 = (10317159, 455357364) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 54 + 228 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win3.lo win3.hi 1 (win3.ones 4) = true := by
  change rowCheck 1501 1750 1 ⟨128, 174, 54, 54, 24, 4, 10061⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win3.o5: S=138, D=188, w=58, t=55, u=25, g=5, A=25615
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 584, 608, 631, 653, 674, 694, 713, 731, 748, 764, 779, 793, 806, 818, 829, 839, 848, 856, 863, 869, 874]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855]
private theorem hMF_o5 : cFastB 58 55 25 246 55 58 = 878 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 878 = 29 := by decide +kernel
private theorem hML_o5 : buildCMid 58 55 25 246 (nmin (188 + 1) 55) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 878 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 188 58 55 25 = (140646, 15181704, 5221429) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 138 58 55 25 80 109 0 = 695920 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 138 58 55 25 80 29 695920 = 5147984 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 138 58 55 25 29 0 5147984 = 5672794 := by decide +kernel
private theorem hTR_o5 : triRankFastB 138 188 58 55 25 = 5672794 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 188 58 55 25 246 5 29 cML_o5 rIL_o5 878 40 264 0 0 = (984501, 8873226) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 188 58 55 25 246 5 29 cML_o5 rIL_o5 878 40 224 984501 8873226 = (5476471, 81416365) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 188 58 55 25 246 5 29 cML_o5 rIL_o5 878 40 184 5476471 81416365 = (9478160, 261829193) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 188 58 55 25 246 5 29 cML_o5 rIL_o5 878 40 144 9478160 261829193 = (12081360, 480951313) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 188 58 55 25 246 5 29 cML_o5 rIL_o5 878 40 104 12081360 480951313 = (13284265, 627755557) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 188 58 55 25 246 5 29 cML_o5 rIL_o5 878 40 64 13284265 627755557 = (13438329, 651595652) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 188 58 55 25 246 5 29 cML_o5 rIL_o5 878 40 24 13438329 651595652 = (13438329, 651595652) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 188 58 55 25 246 5 29 cML_o5 rIL_o5 878 24 0 13438329 651595652 = (13438329, 651595652) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 188 58 55 25 246 5 = (13438329, 651595652) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 58 + 246 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win3.lo win3.hi 1 (win3.ones 5) = true := by
  change rowCheck 1501 1750 1 ⟨138, 188, 58, 55, 25, 5, 25615⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win3.o6: S=140, D=190, w=59, t=59, u=26, g=6, A=11888
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898]
private theorem hMF_o6 : cFastB 59 59 26 249 59 59 = 918 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 918 = 30 := by decide +kernel
private theorem hML_o6 : buildCMid 59 59 26 249 (nmin (190 + 1) 59) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 918 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 190 59 59 26 = (148257, 16199181, 5627799) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 140 59 59 26 80 111 0 = 740846 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 140 59 59 26 80 31 740846 = 5443482 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 140 59 59 26 31 0 5443482 = 6082347 := by decide +kernel
private theorem hTR_o6 : triRankFastB 140 190 59 59 26 = 6082347 := by
  apply triRankFastB_of_chunk
  rw [show 190 + 1 = 80 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 111 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 190 59 59 26 249 6 30 cML_o6 rIL_o6 918 40 268 0 0 = (990451, 9917066) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 190 59 59 26 249 6 30 cML_o6 rIL_o6 918 40 228 990451 9917066 = (5633932, 88646221) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 190 59 59 26 249 6 30 cML_o6 rIL_o6 918 40 188 5633932 88646221 = (9845469, 281108805) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 190 59 59 26 249 6 30 cML_o6 rIL_o6 918 40 148 9845469 281108805 = (12595549, 514303465) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 190 59 59 26 249 6 30 cML_o6 rIL_o6 918 40 108 12595549 514303465 = (13880595, 672085851) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 190 59 59 26 249 6 30 cML_o6 rIL_o6 918 40 68 13880595 672085851 = (14052703, 698892204) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 190 59 59 26 249 6 30 cML_o6 rIL_o6 918 40 28 14052703 698892204 = (14052703, 698892204) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 190 59 59 26 249 6 30 cML_o6 rIL_o6 918 28 0 14052703 698892204 = (14052703, 698892204) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 190 59 59 26 249 6 = (14052703, 698892204) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 59 + 249 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win3.lo win3.hi 1 (win3.ones 6) = true := by
  change rowCheck 1501 1750 1 ⟨140, 190, 59, 59, 26, 6, 11888⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win3.o7: S=144, D=195, w=62, t=62, u=27, g=7, A=10530
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 657, 683, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005, 1007]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005]
private theorem hMF_o7 : cFastB 62 62 27 257 62 62 = 1008 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1008 = 31 := by decide +kernel
private theorem hML_o7 : buildCMid 62 62 27 257 (nmin (195 + 1) 62) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1008 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 195 62 62 27 = (166320, 18706884, 6623778) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 144 62 62 27 80 116 0 = 816500 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 144 62 62 27 80 36 816500 = 6028922 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 144 62 62 27 36 0 6028922 = 7008971 := by decide +kernel
private theorem hTR_o7 : triRankFastB 144 195 62 62 27 = 7008971 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 80 + 116 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 116 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 195 62 62 27 257 7 31 cML_o7 rIL_o7 1008 40 279 0 0 = (1014251, 11168673) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 195 62 62 27 257 7 31 cML_o7 rIL_o7 1008 40 239 1014251 11168673 = (6037842, 98133952) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 195 62 62 27 257 7 31 cML_o7 rIL_o7 1008 40 199 6037842 98133952 = (10851365, 312903169) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 195 62 62 27 257 7 31 cML_o7 rIL_o7 1008 40 159 10851365 312903169 = (14064765, 581682849) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 195 62 62 27 257 7 31 cML_o7 rIL_o7 1008 40 119 14064765 581682849 = (15666646, 777094272) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 195 62 62 27 257 7 31 cML_o7 rIL_o7 1008 40 79 15666646 777094272 = (15946956, 820813402) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 195 62 62 27 257 7 31 cML_o7 rIL_o7 1008 40 39 15946956 820813402 = (15946956, 820813402) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 195 62 62 27 257 7 31 cML_o7 rIL_o7 1008 39 0 15946956 820813402 = (15946956, 820813402) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 195 62 62 27 257 7 = (15946956, 820813402) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 62 + 257 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  exact hPK_o7_7
private theorem row_o7_ok : rowCheck win3.lo win3.hi 1 (win3.ones 7) = true := by
  change rowCheck 1501 1750 1 ⟨144, 195, 62, 62, 27, 7, 10530⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win3.o8: S=148, D=202, w=64, t=64, u=28, g=8, A=12048
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 695, 722, 748, 773, 797, 820, 842, 863, 883, 902, 920, 937, 953, 968, 982, 995, 1007, 1018, 1028, 1037, 1045, 1052, 1058, 1063, 1067, 1070, 1072]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048]
private theorem hMF_o8 : cFastB 64 64 28 266 64 64 = 1073 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1073 = 32 := by decide +kernel
private theorem hML_o8 : buildCMid 64 64 28 266 (nmin (202 + 1) 64) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1073 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 202 64 64 28 = (183483, 21368795, 7548526) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 148 64 64 28 80 123 0 = 797664 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 148 64 64 28 80 43 797664 = 6280128 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 148 64 64 28 43 0 6280128 = 7866077 := by decide +kernel
private theorem hTR_o8 : triRankFastB 148 202 64 64 28 = 7866077 := by
  apply triRankFastB_of_chunk
  rw [show 202 + 1 = 80 + 123 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 123 = 80 + 43 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 202 64 64 28 266 8 32 cML_o8 rIL_o8 1073 40 290 0 0 = (1049951, 12610358) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 202 64 64 28 266 8 32 cML_o8 rIL_o8 1073 40 250 1049951 12610358 = (6441033, 109259187) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 202 64 64 28 266 8 32 cML_o8 rIL_o8 1073 40 210 6441033 109259187 = (11833417, 348993305) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 202 64 64 28 266 8 32 cML_o8 rIL_o8 1073 40 170 11833417 348993305 = (15525197, 657208225) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 202 64 64 28 266 8 32 cML_o8 rIL_o8 1073 40 130 15525197 657208225 = (17500258, 898532364) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 202 64 64 28 266 8 32 cML_o8 rIL_o8 1073 40 90 17500258 898532364 = (17955947, 970246453) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 202 64 64 28 266 8 32 cML_o8 rIL_o8 1073 40 50 17955947 970246453 = (17956991, 970448360) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 202 64 64 28 266 8 32 cML_o8 rIL_o8 1073 40 10 17956991 970448360 = (17956991, 970448360) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 202 64 64 28 266 8 32 cML_o8 rIL_o8 1073 10 0 17956991 970448360 = (17956991, 970448360) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 202 64 64 28 266 8 = (17956991, 970448360) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 64 + 266 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win3.lo win3.hi 1 (win3.ones 8) = true := by
  change rowCheck 1501 1750 1 ⟨148, 202, 64, 64, 28, 8, 12048⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win3.o9: S=162, D=220, w=73, t=73, u=32, g=1, A=797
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
private theorem row_o9_ok : rowCheck win3.lo win3.hi 1 (win3.ones 9) = true := by
  change rowCheck 1501 1750 1 ⟨162, 220, 73, 73, 32, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win3.h0: S=55, D=75, w=23, t=23, u=10, g=1, A=85
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153]
private theorem hMF_h0 : cFastB 23 23 10 98 23 23 = 154 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 154 = 12 := by decide +kernel
private theorem hML_h0 : buildCMid 23 23 10 98 (nmin (75 + 1) 23) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 154 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 75 23 23 10 = (9933, 427581, 145662) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 55 23 23 10 76 0 0 = 161025 := by decide +kernel
private theorem hTR_h0 : triRankFastB 55 75 23 23 10 = 161025 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 75 23 23 10 98 1 12 cML_h0 rIL_h0 154 40 81 0 0 = (222296, 1627726) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 75 23 23 10 98 1 12 cML_h0 rIL_h0 154 40 41 222296 1627726 = (394834, 7090566) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 75 23 23 10 98 1 12 cML_h0 rIL_h0 154 40 1 394834 7090566 = (402094, 7529752) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 75 23 23 10 98 1 12 cML_h0 rIL_h0 154 1 0 402094 7529752 = (402094, 7529752) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 75 23 23 10 98 1 = (402094, 7529752) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 23 + 98 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win3.lo win3.hi 2 (win3.h0) = true := by
  change rowCheck 1501 1750 2 ⟨55, 75, 23, 23, 10, 1, 85⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win3.h1: S=106, D=144, w=45, t=45, u=20, g=14, A=149
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543, 545]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526]
private theorem hMF_h1 : cFastB 45 45 20 189 45 45 = 546 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 546 = 23 := by decide +kernel
private theorem hML_h1 : buildCMid 45 45 20 189 (nmin (144 + 1) 45) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 14 546 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 144 45 45 20 = (66885, 5542810, 1934380) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 106 45 45 20 80 65 0 = 595365 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 106 45 45 20 65 0 595365 = 2076855 := by decide +kernel
private theorem hTR_h1 : triRankFastB 106 144 45 45 20 = 2076855 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 144 45 45 20 189 14 23 cML_h1 rIL_h1 546 40 194 0 0 = (669151, 12065968) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 144 45 45 20 189 14 23 cML_h1 rIL_h1 546 40 154 669151 12065968 = (2568501, 75344675) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 144 45 45 20 189 14 23 cML_h1 rIL_h1 546 40 114 2568501 75344675 = (3633581, 151423575) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 144 45 45 20 189 14 23 cML_h1 rIL_h1 546 40 74 3633581 151423575 = (3873306, 176771455) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 144 45 45 20 189 14 23 cML_h1 rIL_h1 546 40 34 3873306 176771455 = (3873306, 176771455) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 144 45 45 20 189 14 23 cML_h1 rIL_h1 546 34 0 3873306 176771455 = (3873306, 176771455) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 144 45 45 20 189 14 = (3873306, 176771455) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 45 + 189 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win3.lo win3.hi 2 (win3.h1) = true := by
  change rowCheck 1501 1750 2 ⟨106, 144, 45, 45, 20, 14, 149⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win3_ok : windowCheck win3 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
