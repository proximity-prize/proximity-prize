import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win2.o0: S=101, D=137, w=43, t=42, u=19, g=0, A=22579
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
private theorem row_o0_ok : rowCheck win2.lo win2.hi 1 (win2.ones 0) = true := by
  change rowCheck 1251 1500 1 ⟨101, 137, 43, 42, 19, 0, 22579⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win2.o1: S=107, D=145, w=46, t=45, u=20, g=1, A=23293
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549]
private theorem hMF_o1 : cFastB 46 45 20 191 45 46 = 566 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 566 = 23 := by decide +kernel
private theorem hML_o1 : buildCMid 46 45 20 191 (nmin (145 + 1) 45) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 566 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 145 46 45 20 = (69641, 5821100, 2052245) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 107 46 45 20 80 66 0 = 622437 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 107 46 45 20 66 0 622437 = 2185025 := by decide +kernel
private theorem hTR_o1 : triRankFastB 107 145 46 45 20 = 2185025 := by
  apply triRankFastB_of_chunk
  rw [show 145 + 1 = 80 + 66 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 145 46 45 20 191 1 23 cML_o1 rIL_o1 566 40 197 0 0 = (752451, 3781251) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 145 46 45 20 191 1 23 cML_o1 rIL_o1 566 40 157 752451 3781251 = (3146797, 39722931) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 145 46 45 20 191 1 23 cML_o1 rIL_o1 566 40 117 3146797 39722931 = (4798676, 119142519) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 145 46 45 20 191 1 23 cML_o1 rIL_o1 566 40 77 4798676 119142519 = (5547432, 183313577) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 145 46 45 20 191 1 23 cML_o1 rIL_o1 566 40 37 5547432 183313577 = (5627365, 192668769) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 145 46 45 20 191 1 23 cML_o1 rIL_o1 566 37 0 5627365 192668769 = (5627365, 192668769) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 145 46 45 20 191 1 = (5627365, 192668769) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 46 + 191 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win2.lo win2.hi 1 (win2.ones 1) = true := by
  change rowCheck 1251 1500 1 ⟨107, 145, 46, 45, 20, 1, 23293⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win2.o2: S=116, D=158, w=50, t=47, u=21, g=2, A=42763
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 450, 470, 489, 507, 524, 540, 555, 569, 582, 594, 605, 615, 624, 632, 639, 645, 650]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641]
private theorem hMF_o2 : cFastB 50 47 21 208 47 50 = 654 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 654 = 25 := by decide +kernel
private theorem hML_o2 : buildCMid 50 47 21 208 (nmin (158 + 1) 47) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 654 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 158 50 47 21 = (87778, 7985850, 2793639) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 116 50 47 21 80 79 0 = 640979 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 116 50 47 21 79 0 640979 = 2968772 := by decide +kernel
private theorem hTR_o2 : triRankFastB 116 158 50 47 21 = 2968772 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 158 50 47 21 208 2 25 cML_o2 rIL_o2 654 40 218 0 0 = (823851, 4960170) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 158 50 47 21 208 2 25 cML_o2 rIL_o2 654 40 178 823851 4960170 = (3810901, 49785985) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 158 50 47 21 208 2 25 cML_o2 rIL_o2 654 40 138 3810901 49785985 = (6053496, 154751387) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 158 50 47 21 208 2 25 cML_o2 rIL_o2 654 40 98 6053496 154751387 = (7250552, 256820955) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 158 50 47 21 208 2 25 cML_o2 rIL_o2 654 40 58 7250552 256820955 = (7512022, 287972223) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 158 50 47 21 208 2 25 cML_o2 rIL_o2 654 40 18 7512022 287972223 = (7512086, 287982113) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 158 50 47 21 208 2 25 cML_o2 rIL_o2 654 18 0 7512086 287982113 = (7512086, 287982113) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 158 50 47 21 208 2 = (7512086, 287982113) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 50 + 208 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win2.lo win2.hi 1 (win2.ones 2) = true := by
  change rowCheck 1251 1500 1 ⟨116, 158, 50, 47, 21, 2, 42763⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win2.o3: S=122, D=166, w=52, t=52, u=21, g=3, A=7006
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684]
private theorem hMF_o3 : cFastB 52 52 21 218 52 52 = 704 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 704 = 26 := by decide +kernel
private theorem hML_o3 : buildCMid 52 52 21 218 (nmin (166 + 1) 52) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 704 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 166 52 52 21 = (99264, 9485168, 3285073) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 122 52 52 21 80 87 0 = 655714 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 122 52 52 21 80 7 655714 = 3525920 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 122 52 52 21 7 0 3525920 = 3535790 := by decide +kernel
private theorem hTR_o3 : triRankFastB 122 166 52 52 21 = 3535790 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 166 52 52 21 218 3 26 cML_o3 rIL_o3 704 40 230 0 0 = (865501, 6074444) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 166 52 52 21 218 3 26 cML_o3 rIL_o3 704 40 190 865501 6074444 = (4194203, 58304962) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 166 52 52 21 218 3 26 cML_o3 rIL_o3 704 40 150 4194203 58304962 = (6800141, 180701717) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 166 52 52 21 218 3 26 cML_o3 rIL_o3 704 40 110 6800141 180701717 = (8281461, 307676477) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 166 52 52 21 218 3 26 cML_o3 rIL_o3 704 40 70 8281461 307676477 = (8701156, 358490137) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 166 52 52 21 218 3 26 cML_o3 rIL_o3 704 40 30 8701156 358490137 = (8705096, 359095463) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 166 52 52 21 218 3 26 cML_o3 rIL_o3 704 30 0 8705096 359095463 = (8705096, 359095463) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 166 52 52 21 218 3 = (8705096, 359095463) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 52 + 218 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6
private theorem row_o3_ok : rowCheck win2.lo win2.hi 1 (win2.ones 3) = true := by
  change rowCheck 1251 1500 1 ⟨122, 166, 52, 52, 21, 3, 7006⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win2.o4: S=126, D=172, w=53, t=53, u=22, g=4, A=49620
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 505, 526, 546, 565, 583, 600, 616, 631, 645, 658, 670, 681, 691, 700, 708, 715, 721, 726, 730, 733, 735]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726]
private theorem hMF_o4 : cFastB 53 53 22 225 53 53 = 736 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 736 = 27 := by decide +kernel
private theorem hML_o4 : buildCMid 53 53 22 225 (nmin (172 + 1) 53) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 736 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 172 53 53 22 = (107824, 10653968, 3651756) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 126 53 53 22 80 93 0 = 641652 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 126 53 53 22 80 13 641652 = 3905919 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 126 53 53 22 13 0 3905919 = 3959154 := by decide +kernel
private theorem hTR_o4 : triRankFastB 126 172 53 53 22 = 3959154 := by
  apply triRankFastB_of_chunk
  rw [show 172 + 1 = 80 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 93 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 172 53 53 22 225 4 27 cML_o4 rIL_o4 736 40 238 0 0 = (895251, 7177140) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 172 53 53 22 225 4 27 cML_o4 rIL_o4 736 40 198 895251 7177140 = (4467346, 66462008) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 172 53 53 22 225 4 27 cML_o4 rIL_o4 736 40 158 4467346 66462008 = (7324628, 203736250) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 172 53 53 22 225 4 27 cML_o4 rIL_o4 736 40 118 7324628 203736250 = (9005988, 349946450) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 172 53 53 22 225 4 27 cML_o4 rIL_o4 736 40 78 9005988 349946450 = (9551533, 417067765) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 172 53 53 22 225 4 27 cML_o4 rIL_o4 736 40 38 9551533 417067765 = (9564287, 419043805) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 172 53 53 22 225 4 27 cML_o4 rIL_o4 736 38 0 9564287 419043805 = (9564287, 419043805) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 172 53 53 22 225 4 = (9564287, 419043805) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 53 + 225 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  exact hPK_o4_6
private theorem row_o4_ok : rowCheck win2.lo win2.hi 1 (win2.ones 4) = true := by
  change rowCheck 1251 1500 1 ⟨126, 172, 53, 53, 22, 4, 49620⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win2.o5: S=132, D=179, w=56, t=56, u=23, g=5, A=8430
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 563, 585, 606, 626, 645, 663, 680, 696, 711, 725, 738, 750, 761, 771, 780, 788, 795, 801, 806, 810, 813, 815]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796]
private theorem hMF_o5 : cFastB 56 56 23 235 56 56 = 816 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 816 = 28 := by decide +kernel
private theorem hML_o5 : buildCMid 56 56 23 235 (nmin (179 + 1) 56) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 816 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 179 56 56 23 = (124032, 12778492, 4432024) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 132 56 56 23 80 100 0 = 710755 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 132 56 56 23 80 20 710755 = 4618566 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 132 56 56 23 20 0 4618566 = 4799901 := by decide +kernel
private theorem hTR_o5 : triRankFastB 132 179 56 56 23 = 4799901 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 179 56 56 23 235 5 28 cML_o5 rIL_o5 816 40 251 0 0 = (930951, 8392725) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 179 56 56 23 235 5 28 cML_o5 rIL_o5 816 40 211 930951 8392725 = (4938492, 75926087) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 179 56 56 23 235 5 28 cML_o5 rIL_o5 816 40 171 4938492 75926087 = (8322478, 235184662) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 179 56 56 23 235 5 28 cML_o5 rIL_o5 816 40 131 8322478 235184662 = (10404438, 414413182) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 179 56 56 23 235 5 28 cML_o5 rIL_o5 816 40 91 10404438 414413182 = (11202044, 512586980) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 179 56 56 23 235 5 28 cML_o5 rIL_o5 816 40 51 11202044 512586980 = (11247309, 519603444) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 179 56 56 23 235 5 28 cML_o5 rIL_o5 816 40 11 11247309 519603444 = (11247309, 519603444) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 179 56 56 23 235 5 28 cML_o5 rIL_o5 816 11 0 11247309 519603444 = (11247309, 519603444) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 179 56 56 23 235 5 = (11247309, 519603444) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 56 + 235 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win2.lo win2.hi 1 (win2.ones 5) = true := by
  change rowCheck 1251 1500 1 ⟨132, 179, 56, 56, 23, 5, 8430⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win2.o6: S=132, D=180, w=56, t=56, u=25, g=6, A=61903
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807]
private theorem hMF_o6 : cFastB 56 56 25 236 56 56 = 832 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_o6 : buildCMid 56 56 25 236 (nmin (180 + 1) 56) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 832 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 180 56 56 25 = (127296, 13179920, 4590235) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 132 56 56 25 80 101 0 = 696812 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 132 56 56 25 80 21 696812 = 4685303 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 132 56 56 25 21 0 4685303 = 4892510 := by decide +kernel
private theorem hTR_o6 : triRankFastB 132 180 56 56 25 = 4892510 := by
  apply triRankFastB_of_chunk
  rw [show 180 + 1 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 180 56 56 25 236 6 28 cML_o6 rIL_o6 832 40 252 0 0 = (930951, 9323676) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 180 56 56 25 236 6 28 cML_o6 rIL_o6 832 40 212 930951 9323676 = (4995699, 82101441) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 180 56 56 25 236 6 28 cML_o6 rIL_o6 832 40 172 4995699 82101441 = (8424372, 249084018) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 180 56 56 25 236 6 28 cML_o6 rIL_o6 832 40 132 8424372 249084018 = (10524252, 433391818) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 180 56 56 25 236 6 28 cML_o6 rIL_o6 832 40 92 10524252 433391818 = (11315508, 532056156) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 180 56 56 25 236 6 28 cML_o6 rIL_o6 832 40 52 11315508 532056156 = (11356643, 538498324) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 180 56 56 25 236 6 28 cML_o6 rIL_o6 832 40 12 11356643 538498324 = (11356643, 538498324) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 180 56 56 25 236 6 28 cML_o6 rIL_o6 832 12 0 11356643 538498324 = (11356643, 538498324) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 180 56 56 25 236 6 = (11356643, 538498324) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 56 + 236 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win2.lo win2.hi 1 (win2.ones 6) = true := by
  change rowCheck 1251 1500 1 ⟨132, 180, 56, 56, 25, 6, 61903⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win2.o7: S=136, D=184, w=59, t=59, u=26, g=7, A=27928
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908]
private theorem hMF_o7 : cFastB 59 59 26 243 59 59 = 918 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 918 = 30 := by decide +kernel
private theorem hML_o7 : buildCMid 59 59 26 243 (nmin (184 + 1) 59) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 918 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 184 59 59 26 = (142749, 15166431, 5413365) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 136 59 59 26 80 105 0 = 799820 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 136 59 59 26 80 25 799820 = 5336783 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 136 59 59 26 25 0 5336783 = 5681933 := by decide +kernel
private theorem hTR_o7 : triRankFastB 136 184 59 59 26 = 5681933 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 184 59 59 26 243 7 30 cML_o7 rIL_o7 918 40 262 0 0 = (948801, 10450494) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 184 59 59 26 243 7 30 cML_o7 rIL_o7 918 40 222 948801 10450494 = (5363480, 90541231) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 184 59 59 26 243 7 30 cML_o7 rIL_o7 918 40 182 5363480 90541231 = (9285091, 276934716) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 184 59 59 26 243 7 30 cML_o7 rIL_o7 918 40 142 9285091 276934716 = (11742891, 489794456) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 184 59 59 26 243 7 30 cML_o7 rIL_o7 918 40 102 11742891 489794456 = (12747001, 614311868) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 184 59 59 26 243 7 30 cML_o7 rIL_o7 918 40 62 12747001 614311868 = (12823987, 626348986) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 184 59 59 26 243 7 30 cML_o7 rIL_o7 918 40 22 12823987 626348986 = (12823987, 626348986) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 184 59 59 26 243 7 30 cML_o7 rIL_o7 918 22 0 12823987 626348986 = (12823987, 626348986) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 184 59 59 26 243 7 = (12823987, 626348986) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 59 + 243 = 40 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 262 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  exact hPK_o7_7
private theorem row_o7_ok : rowCheck win2.lo win2.hi 1 (win2.ones 7) = true := by
  change rowCheck 1251 1500 1 ⟨136, 184, 59, 59, 26, 7, 27928⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win2.o8: S=142, D=193, w=61, t=61, u=26, g=8, A=11461
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 647, 672, 696, 719, 741, 762, 782, 801, 819, 836, 852, 867, 881, 894, 906, 917, 927, 936, 944, 951, 957, 962, 966, 969, 971]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948]
private theorem hMF_o8 : cFastB 61 61 26 254 61 61 = 972 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 972 = 31 := by decide +kernel
private theorem hML_o8 : buildCMid 61 61 26 254 (nmin (193 + 1) 61) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 972 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 193 61 61 26 = (158922, 17677602, 6213618) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 142 61 61 26 80 114 0 = 776298 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 142 61 61 26 80 34 776298 = 5751516 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 142 61 61 26 34 0 5751516 = 6579399 := by decide +kernel
private theorem hTR_o8 : triRankFastB 142 193 61 61 26 = 6579399 := by
  apply triRankFastB_of_chunk
  rw [show 193 + 1 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 193 61 61 26 254 8 31 cML_o8 rIL_o8 972 40 275 0 0 = (996401, 11969207) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 193 61 61 26 254 8 31 cML_o8 rIL_o8 972 40 235 996401 11969207 = (5812849, 102389453) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 193 61 61 26 254 8 31 cML_o8 rIL_o8 972 40 195 5812849 102389453 = (10282233, 314731972) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 193 61 61 26 254 8 31 cML_o8 rIL_o8 972 40 155 10282233 314731972 = (13202953, 567944332) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 193 61 61 26 254 8 31 cML_o8 rIL_o8 972 40 115 13202953 567944332 = (14571567, 738780436) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 193 61 61 26 254 8 31 cML_o8 rIL_o8 972 40 75 14571567 738780436 = (14754759, 767754782) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 193 61 61 26 254 8 31 cML_o8 rIL_o8 972 40 35 14754759 767754782 = (14754759, 767754782) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 193 61 61 26 254 8 31 cML_o8 rIL_o8 972 35 0 14754759 767754782 = (14754759, 767754782) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 193 61 61 26 254 8 = (14754759, 767754782) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 61 + 254 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  exact hPK_o8_7
private theorem row_o8_ok : rowCheck win2.lo win2.hi 1 (win2.ones 8) = true := by
  change rowCheck 1251 1500 1 ⟨142, 193, 61, 61, 26, 8, 11461⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win2.o9: S=162, D=220, w=73, t=73, u=32, g=1, A=797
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
private theorem row_o9_ok : rowCheck win2.lo win2.hi 1 (win2.ones 9) = true := by
  change rowCheck 1251 1500 1 ⟨162, 220, 73, 73, 32, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win2.h0: S=62, D=84, w=26, t=25, u=11, g=1, A=87
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179]
private theorem hMF_h0 : cFastB 26 25 11 110 25 26 = 191 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 191 = 13 := by decide +kernel
private theorem hML_h0 : buildCMid 26 25 11 110 (nmin (84 + 1) 25) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 191 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 84 26 25 11 = (13765, 664035, 227250) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 62 26 25 11 80 5 0 = 251056 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 62 26 25 11 5 0 251056 = 253121 := by decide +kernel
private theorem hTR_h0 : triRankFastB 62 84 26 25 11 = 253121 := by
  apply triRankFastB_of_chunk
  rw [show 84 + 1 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 84 26 25 11 110 1 13 cML_h0 rIL_h0 191 40 96 0 0 = (293815, 1927853) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 84 26 25 11 110 1 13 cML_h0 rIL_h0 191 40 56 293815 1927853 = (590354, 10751737) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 84 26 25 11 110 1 13 cML_h0 rIL_h0 191 40 16 590354 10751737 = (628004, 13026413) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 84 26 25 11 110 1 13 cML_h0 rIL_h0 191 16 0 628004 13026413 = (628004, 13026413) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 84 26 25 11 110 1 = (628004, 13026413) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 26 + 110 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win2.lo win2.hi 2 (win2.h0) = true := by
  change rowCheck 1251 1500 2 ⟨62, 84, 26, 25, 11, 1, 87⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win2.h1: S=114, D=155, w=49, t=49, u=22, g=18, A=169
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 413, 434, 454, 473, 491, 508, 524, 539, 553, 566, 578, 589, 599, 608, 616, 623, 629, 634, 638, 641, 643]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643]
private theorem hMF_h1 : cFastB 49 49 22 204 49 49 = 644 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 644 = 25 := by decide +kernel
private theorem hML_h1 : buildCMid 49 49 22 204 (nmin (155 + 1) 49) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 18 644 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 155 49 49 22 = (84686, 7565390, 2669840) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 114 49 49 22 80 76 0 = 650884 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 114 49 49 22 76 0 650884 = 2817303 := by decide +kernel
private theorem hTR_h1 : triRankFastB 114 155 49 49 22 = 2817303 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 155 49 49 22 204 18 25 cML_h1 rIL_h1 644 40 213 0 0 = (710801, 15657745) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 155 49 49 22 204 18 25 cML_h1 rIL_h1 644 40 173 710801 15657745 = (3080822, 99304308) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 155 49 49 22 204 18 25 cML_h1 rIL_h1 644 40 133 3080822 99304308 = (4547302, 205942388) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 155 49 49 22 204 18 25 cML_h1 rIL_h1 644 40 93 4547302 205942388 = (5000857, 255369352) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 155 49 49 22 204 18 25 cML_h1 rIL_h1 644 40 53 5000857 255369352 = (5003669, 255773151) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 155 49 49 22 204 18 25 cML_h1 rIL_h1 644 40 13 5003669 255773151 = (5003669, 255773151) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 155 49 49 22 204 18 25 cML_h1 rIL_h1 644 13 0 5003669 255773151 = (5003669, 255773151) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 155 49 49 22 204 18 = (5003669, 255773151) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 49 + 204 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win2.lo win2.hi 2 (win2.h1) = true := by
  change rowCheck 1251 1500 2 ⟨114, 155, 49, 49, 22, 18, 169⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win2_ok : windowCheck win2 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
