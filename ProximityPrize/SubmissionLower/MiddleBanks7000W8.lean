import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win8.o0: S=101, D=137, w=43, t=42, u=19, g=0, A=57816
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
private theorem row_o0_ok : rowCheck win8.lo win8.hi 1 (win8.ones 0) = true := by
  change rowCheck 3051 3275 1 ⟨101, 137, 43, 42, 19, 0, 57816⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win8.o1: S=116, D=157, w=50, t=50, u=21, g=1, A=57816
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 450, 470, 489, 507, 524, 540, 555, 569, 582, 594, 605, 615, 624, 632, 639, 645, 650, 654, 657, 659]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647]
private theorem hMF_o1 : cFastB 50 50 21 207 50 50 = 660 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 660 = 25 := by decide +kernel
private theorem hML_o1 : buildCMid 50 50 21 207 (nmin (157 + 1) 50) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 660 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 157 50 50 21 = (87780, 7949975, 2804637) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 116 50 50 21 80 78 0 = 674125 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 116 50 50 21 78 0 674125 = 2986275 := by decide +kernel
private theorem hTR_o1 : triRankFastB 116 157 50 50 21 = 2986275 := by
  apply triRankFastB_of_chunk
  rw [show 157 + 1 = 80 + 78 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 157 50 50 21 207 1 25 cML_o1 rIL_o1 660 40 217 0 0 = (823851, 4136319) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 157 50 50 21 207 1 25 cML_o1 rIL_o1 660 40 177 823851 4136319 = (3844383, 44756935) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 157 50 50 21 207 1 25 cML_o1 rIL_o1 660 40 137 3844383 44756935 = (6151755, 146184660) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 157 50 50 21 207 1 25 cML_o1 rIL_o1 660 40 97 6151755 146184660 = (7405450, 249501168) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 157 50 50 21 207 1 25 cML_o1 rIL_o1 660 40 57 7405450 249501168 = (7701620, 284054326) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 157 50 50 21 207 1 25 cML_o1 rIL_o1 660 40 17 7701620 284054326 = (7701999, 284111463) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 157 50 50 21 207 1 25 cML_o1 rIL_o1 660 17 0 7701999 284111463 = (7701999, 284111463) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 157 50 50 21 207 1 = (7701999, 284111463) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 50 + 207 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win8.lo win8.hi 1 (win8.ones 1) = true := by
  change rowCheck 3051 3275 1 ⟨116, 157, 50, 50, 21, 1, 57816⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win8.o2: S=128, D=174, w=54, t=54, u=24, g=2, A=28908
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 499, 522, 544, 565, 585, 604, 622, 639, 655, 670, 684, 697, 709, 720, 730, 739, 747, 754, 760, 765, 769, 772, 774]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747]
private theorem hMF_o2 : cFastB 54 54 24 228 54 54 = 775 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 775 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 54 54 24 228 (nmin (174 + 1) 54) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 775 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 174 54 54 24 = (114700, 11476200, 3986200) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 128 54 54 24 80 95 0 = 683856 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 128 54 54 24 80 15 683856 = 4215870 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 128 54 54 24 15 0 4215870 = 4295770 := by decide +kernel
private theorem hTR_o2 : triRankFastB 128 174 54 54 24 = 4295770 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 174 54 54 24 228 2 27 cML_o2 rIL_o2 775 40 242 0 0 = (919051, 5528794) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 174 54 54 24 228 2 27 cML_o2 rIL_o2 775 40 202 919051 5528794 = (4770623, 57161663) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 174 54 54 24 228 2 27 cML_o2 rIL_o2 775 40 162 4770623 57161663 = (8010512, 193716811) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 174 54 54 24 228 2 27 cML_o2 rIL_o2 775 40 122 8010512 193716811 = (10016972, 356190311) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 174 54 54 24 228 2 27 cML_o2 rIL_o2 775 40 82 10016972 356190311 = (10804298, 448990191) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 174 54 54 24 228 2 27 cML_o2 rIL_o2 775 40 42 10804298 448990191 = (10855184, 456586181) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 174 54 54 24 228 2 27 cML_o2 rIL_o2 775 40 2 10855184 456586181 = (10855184, 456586181) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 174 54 54 24 228 2 27 cML_o2 rIL_o2 775 2 0 10855184 456586181 = (10855184, 456586181) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 174 54 54 24 228 2 = (10855184, 456586181) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 54 + 228 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win8.lo win8.hi 1 (win8.ones 2) = true := by
  change rowCheck 3051 3275 1 ⟨128, 174, 54, 54, 24, 2, 28908⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win8.o3: S=140, D=191, w=59, t=59, u=26, g=3, A=74654
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912]
private theorem hMF_o3 : cFastB 59 59 26 250 59 59 = 918 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 918 = 30 := by decide +kernel
private theorem hML_o3 : buildCMid 59 59 26 250 (nmin (191 + 1) 59) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 918 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 191 59 59 26 = (149175, 16374519, 5663538) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 140 59 59 26 80 112 0 = 712468 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 140 59 59 26 80 32 712468 = 5387619 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 140 59 59 26 32 0 5387619 = 6082401 := by decide +kernel
private theorem hTR_o3 : triRankFastB 140 191 59 59 26 = 6082401 := by
  apply triRankFastB_of_chunk
  rw [show 191 + 1 = 80 + 112 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 112 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 191 59 59 26 250 3 30 cML_o3 rIL_o3 918 40 269 0 0 = (1014251, 7111669) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 191 59 59 26 250 3 30 cML_o3 rIL_o3 918 40 229 1014251 7111669 = (5806051, 71030566) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 191 59 59 26 250 3 30 cML_o3 rIL_o3 918 40 189 5806051 71030566 = (10284146, 247896580) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 191 59 59 26 250 3 30 cML_o3 rIL_o3 918 40 149 10284146 247896580 = (13313026, 484791640) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 191 59 59 26 250 3 30 cML_o3 rIL_o3 918 40 109 13313026 484791640 = (14874192, 666716888) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 191 59 59 26 250 3 30 cML_o3 rIL_o3 918 40 69 14874192 666716888 = (15191062, 714425073) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 191 59 59 26 250 3 30 cML_o3 rIL_o3 918 40 29 15191062 714425073 = (15191110, 714434088) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 191 59 59 26 250 3 30 cML_o3 rIL_o3 918 29 0 15191110 714434088 = (15191110, 714434088) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 191 59 59 26 250 3 = (15191110, 714434088) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 59 + 250 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win8.lo win8.hi 1 (win8.ones 3) = true := by
  change rowCheck 3051 3275 1 ⟨140, 191, 59, 59, 26, 3, 74654⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win8.o4: S=150, D=204, w=65, t=65, u=28, g=4, A=46493
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 696, 724, 751, 777, 802, 826, 849, 871, 892, 912, 931, 949, 966, 982, 997, 1011, 1024, 1036, 1047, 1057, 1066, 1074, 1081, 1087, 1092, 1096, 1099, 1101]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092]
private theorem hMF_o4 : cFastB 65 65 28 269 65 65 = 1102 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1102 = 33 := by decide +kernel
private theorem hML_o4 : buildCMid 65 65 28 269 (nmin (204 + 1) 65) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1102 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 204 65 65 28 = (190095, 22373906, 7929412) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 150 65 65 28 80 125 0 = 831750 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 150 65 65 28 80 45 831750 = 6492641 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 150 65 65 28 45 0 6492641 = 8291210 := by decide +kernel
private theorem hTR_o4 : triRankFastB 150 204 65 65 28 = 8291210 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 204 65 65 28 269 4 33 cML_o4 rIL_o4 1102 40 294 0 0 = (1085651, 8695188) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 204 65 65 28 269 4 33 cML_o4 rIL_o4 1102 40 254 1085651 8695188 = (6768620, 84345537) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 204 65 65 28 269 4 33 cML_o4 rIL_o4 1102 40 214 6768620 84345537 = (12747056, 300130387) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 204 65 65 28 269 4 33 cML_o4 rIL_o4 1102 40 174 12747056 300130387 = (17017776, 616546487) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 204 65 65 28 269 4 33 cML_o4 rIL_o4 1102 40 134 17017776 616546487 = (19525296, 899940187) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 204 65 65 28 269 4 33 cML_o4 rIL_o4 1102 40 94 19525296 899940187 = (20363571, 1025199795) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 204 65 65 28 269 4 33 cML_o4 rIL_o4 1102 40 54 20363571 1025199795 = (20395542, 1031020104) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 204 65 65 28 269 4 33 cML_o4 rIL_o4 1102 40 14 20395542 1031020104 = (20395542, 1031020104) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 204 65 65 28 269 4 33 cML_o4 rIL_o4 1102 14 0 20395542 1031020104 = (20395542, 1031020104) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 204 65 65 28 269 4 = (20395542, 1031020104) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 65 + 269 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win8.lo win8.hi 1 (win8.ones 4) = true := by
  change rowCheck 3051 3275 1 ⟨150, 204, 65, 65, 28, 4, 46493⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win8.o5: S=164, D=222, w=70, t=70, u=30, g=5, A=66838
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 806, 836, 865, 893, 920, 946, 971, 995, 1018, 1040, 1061, 1081, 1100, 1118, 1135, 1151, 1166, 1180, 1193, 1205, 1216, 1226, 1235, 1243, 1250, 1256, 1261, 1265, 1268, 1270]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251]
private theorem hMF_o5 : cFastB 70 70 30 292 70 70 = 1271 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1271 = 35 := by decide +kernel
private theorem hML_o5 : buildCMid 70 70 30 292 (nmin (222 + 1) 70) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1271 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 222 70 70 30 = (238948, 30565008, 10735300) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 164 70 70 30 80 143 0 = 890261 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 164 70 70 30 80 63 890261 = 7223838 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 164 70 70 30 63 0 7223838 = 11482420 := by decide +kernel
private theorem hTR_o5 : triRankFastB 164 222 70 70 30 = 11482420 := by
  apply triRankFastB_of_chunk
  rw [show 222 + 1 = 80 + 143 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 143 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 222 70 70 30 292 5 35 cML_o5 rIL_o5 1271 40 322 0 0 = (1186801, 10688452) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 222 70 70 30 292 5 35 cML_o5 rIL_o5 1271 40 282 1186801 10688452 = (7825854, 101404402) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 222 70 70 30 292 5 35 cML_o5 rIL_o5 1271 40 242 7825854 101404402 = (15637062, 365551462) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 222 70 70 30 292 5 35 cML_o5 rIL_o5 1271 40 202 15637062 365551462 = (21522492, 783256704) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 222 70 70 30 292 5 35 cML_o5 rIL_o5 1271 40 162 21522492 783256704 = (25374392, 1208133964) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 222 70 70 30 292 5 35 cML_o5 rIL_o5 1271 40 122 25374392 1208133964 = (27206306, 1479817698) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 222 70 70 30 292 5 35 cML_o5 rIL_o5 1271 40 82 27206306 1479817698 = (27506810, 1534612580) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 222 70 70 30 292 5 35 cML_o5 rIL_o5 1271 40 42 27506810 1534612580 = (27506810, 1534612580) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 222 70 70 30 292 5 35 cML_o5 rIL_o5 1271 40 2 27506810 1534612580 = (27506810, 1534612580) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 222 70 70 30 292 5 35 cML_o5 rIL_o5 1271 2 0 27506810 1534612580 = (27506810, 1534612580) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 222 70 70 30 292 5 = (27506810, 1534612580) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 70 + 292 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win8.lo win8.hi 1 (win8.ones 5) = true := by
  change rowCheck 3051 3275 1 ⟨164, 222, 70, 70, 30, 5, 66838⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win8.o6: S=174, D=237, w=74, t=74, u=33, g=6, A=29673
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 867, 900, 932, 963, 993, 1022, 1050, 1077, 1103, 1128, 1152, 1175, 1197, 1218, 1238, 1257, 1275, 1292, 1308, 1323, 1337, 1350, 1362, 1373, 1383, 1392, 1400, 1407, 1413, 1418, 1422, 1425, 1427]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419]
private theorem hMF_o6 : cFastB 74 74 33 311 74 74 = 1428 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1428 = 37 := by decide +kernel
private theorem hML_o6 : buildCMid 74 74 33 311 (nmin (237 + 1) 74) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1428 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 237 74 74 33 = (287028, 39149215, 13693211) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 174 74 74 33 80 158 0 = 882630 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 174 74 74 33 80 78 882630 = 7506552 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 174 74 74 33 78 0 7506552 = 14530289 := by decide +kernel
private theorem hTR_o6 : triRankFastB 174 237 74 74 33 = 14530289 := by
  apply triRankFastB_of_chunk
  rw [show 237 + 1 = 80 + 158 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 158 = 80 + 78 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 237 74 74 33 311 6 37 cML_o6 rIL_o6 1428 40 345 0 0 = (1270101, 12705999) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 237 74 74 33 311 6 37 cML_o6 rIL_o6 1428 40 305 1270101 12705999 = (8669240, 118120374) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 237 74 74 33 311 6 37 cML_o6 rIL_o6 1428 40 265 8669240 118120374 = (18285677, 428269232) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 237 74 74 33 311 6 37 cML_o6 rIL_o6 1428 40 225 18285677 428269232 = (25783907, 942798007) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 237 74 74 33 311 6 37 cML_o6 rIL_o6 1428 40 185 25783907 942798007 = (30998107, 1506519687) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 237 74 74 33 311 6 37 cML_o6 rIL_o6 1428 40 145 30998107 1506519687 = (33927916, 1936809971) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 237 74 74 33 311 6 37 cML_o6 rIL_o6 1428 40 105 33927916 1936809971 = (34796656, 2095909321) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 237 74 74 33 311 6 37 cML_o6 rIL_o6 1428 40 65 34796656 2095909321 = (34818232, 2100593870) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 237 74 74 33 311 6 37 cML_o6 rIL_o6 1428 40 25 34818232 2100593870 = (34818232, 2100593870) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 237 74 74 33 311 6 37 cML_o6 rIL_o6 1428 25 0 34818232 2100593870 = (34818232, 2100593870) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 237 74 74 33 311 6 = (34818232, 2100593870) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 74 + 311 = 40 + 345 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 345 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win8.lo win8.hi 1 (win8.ones 6) = true := by
  change rowCheck 3051 3275 1 ⟨174, 237, 74, 74, 33, 6, 29673⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win8.o7: S=190, D=259, w=82, t=77, u=35, g=7, A=92911
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1026, 1062, 1098, 1133, 1167, 1200, 1232, 1263, 1293, 1322, 1350, 1377, 1403, 1428, 1452, 1475, 1497, 1518, 1538, 1557, 1575, 1592, 1608, 1623, 1637, 1650, 1662, 1673, 1683, 1692, 1700, 1707]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680]
private theorem hMF_o7 : cFastB 82 77 35 341 77 82 = 1713 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1713 = 41 := by decide +kernel
private theorem hML_o7 : buildCMid 82 77 35 341 (nmin (259 + 1) 77) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1713 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 259 82 77 35 = (375722, 56047314, 19699935) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 190 82 77 35 80 180 0 = 959214 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 190 82 77 35 80 100 959214 = 8258964 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 190 82 77 35 80 20 8258964 = 20450335 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 190 82 77 35 20 0 20450335 = 20720990 := by decide +kernel
private theorem hTR_o7 : triRankFastB 190 259 82 77 35 = 20720990 := by
  apply triRankFastB_of_chunk
  rw [show 259 + 1 = 80 + 180 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 180 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 259 82 77 35 341 7 41 cML_o7 rIL_o7 1713 40 383 0 0 = (1395051, 15347169) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 259 82 77 35 341 7 41 cML_o7 rIL_o7 1713 40 343 1395051 15347169 = (9731564, 140545847) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 259 82 77 35 341 7 41 cML_o7 rIL_o7 1713 40 303 9731564 140545847 = (22762337, 515734610) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 259 82 77 35 341 7 41 cML_o7 rIL_o7 1713 40 263 22762337 515734610 = (33421590, 1185805025) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 259 82 77 35 341 7 41 cML_o7 rIL_o7 1713 40 223 33421590 1185805025 = (41348410, 1997301565) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 259 82 77 35 341 7 41 cML_o7 rIL_o7 1713 40 183 41348410 1997301565 = (46534430, 2732156505) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 259 82 77 35 341 7 41 cML_o7 rIL_o7 1713 40 143 46534430 2732156505 = (49010751, 3177354321) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 259 82 77 35 341 7 41 cML_o7 rIL_o7 1713 40 103 49010751 3177354321 = (49462561, 3274445951) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 259 82 77 35 341 7 41 cML_o7 rIL_o7 1713 40 63 49462561 3274445951 = (49462594, 3274454401) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 259 82 77 35 341 7 41 cML_o7 rIL_o7 1713 40 23 49462594 3274454401 = (49462594, 3274454401) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 259 82 77 35 341 7 41 cML_o7 rIL_o7 1713 23 0 49462594 3274454401 = (49462594, 3274454401) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 259 82 77 35 341 7 = (49462594, 3274454401) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 82 + 341 = 40 + 383 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 383 = 40 + 343 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 343 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win8.lo win8.hi 1 (win8.ones 7) = true := by
  change rowCheck 3051 3275 1 ⟨190, 259, 82, 77, 35, 7, 92911⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win8.o8: S=198, D=270, w=85, t=85, u=36, g=8, A=24490
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 962, 999, 1036, 1073, 1110, 1147, 1184, 1220, 1255, 1289, 1322, 1354, 1385, 1415, 1444, 1472, 1499, 1525, 1550, 1574, 1597, 1619, 1640, 1660, 1679, 1697, 1714, 1730, 1745, 1759, 1772, 1784, 1795, 1805, 1814, 1822, 1829, 1835, 1840, 1844, 1847, 1849]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828]
private theorem hMF_o8 : cFastB 85 85 36 355 85 85 = 1850 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1850 = 43 := by decide +kernel
private theorem hML_o8 : buildCMid 85 85 36 355 (nmin (270 + 1) 85) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1850 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 270 85 85 36 = (422725, 65752700, 23051074) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 198 85 85 36 80 191 0 = 989164 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 198 85 85 36 80 111 989164 = 8539264 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 198 85 85 36 80 31 8539264 = 23308586 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 198 85 85 36 31 0 23308586 = 24266114 := by decide +kernel
private theorem hTR_o8 : triRankFastB 198 270 85 85 36 = 24266114 := by
  apply triRankFastB_of_chunk
  rw [show 270 + 1 = 80 + 191 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 191 = 80 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 111 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 270 85 85 36 355 8 43 cML_o8 rIL_o8 1850 40 400 0 0 = (1454551, 17454610) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 270 85 85 36 355 8 43 cML_o8 rIL_o8 1850 40 360 1454551 17454610 = (10190897, 157198295) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 270 85 85 36 355 8 43 cML_o8 rIL_o8 1850 40 320 10190897 157198295 = (24901694, 574326312) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 270 85 85 36 355 8 43 cML_o8 rIL_o8 1850 40 280 24901694 574326312 = (37212587, 1329866694) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 270 85 85 36 355 8 43 cML_o8 rIL_o8 1850 40 240 37212587 1329866694 = (46582707, 2274136914) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 270 85 85 36 355 8 43 cML_o8 rIL_o8 1850 40 200 46582707 2274136914 = (52992827, 3173256734) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 270 85 85 36 355 8 43 cML_o8 rIL_o8 1850 40 160 52992827 3173256734 = (56449178, 3791673188) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 270 85 85 36 355 8 43 cML_o8 rIL_o8 1850 40 120 56449178 3791673188 = (57390448, 3994538334) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 270 85 85 36 355 8 43 cML_o8 rIL_o8 1850 40 80 57390448 3994538334 = (57407885, 3998916729) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 270 85 85 36 355 8 43 cML_o8 rIL_o8 1850 40 40 57407885 3998916729 = (57407885, 3998916729) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 270 85 85 36 355 8 43 cML_o8 rIL_o8 1850 40 0 57407885 3998916729 = (57407885, 3998916729) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 270 85 85 36 355 8 = (57407885, 3998916729) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 85 + 355 = 40 + 400 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 400 = 40 + 360 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 360 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win8.lo win8.hi 1 (win8.ones 8) = true := by
  change rowCheck 3051 3275 1 ⟨198, 270, 85, 85, 36, 8, 24490⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win8.o9: S=162, D=220, w=73, t=73, u=32, g=1, A=797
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
private theorem row_o9_ok : rowCheck win8.lo win8.hi 1 (win8.ones 9) = true := by
  change rowCheck 3051 3275 1 ⟨162, 220, 73, 73, 32, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win8.h0: S=37, D=50, w=15, t=15, u=6, g=1, A=69
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_h0 : cFastB 15 15 6 65 15 15 = 70 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 15 15 6 65 (nmin (50 + 1) 15) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 70 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 50 15 15 6 = (3045, 87115, 28679) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 37 15 15 6 51 0 0 = 33998 := by decide +kernel
private theorem hTR_h0 : triRankFastB 37 50 15 15 6 = 33998 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 50 15 15 6 65 1 8 cML_h0 rIL_h0 70 40 40 0 0 = (68299, 678516) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 50 15 15 6 65 1 8 cML_h0 rIL_h0 70 40 0 68299 678516 = (79842, 1048454) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 50 15 15 6 65 1 = (79842, 1048454) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 15 + 65 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win8.lo win8.hi 2 (win8.h0) = true := by
  change rowCheck 3051 3275 2 ⟨37, 50, 15, 15, 6, 1, 69⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win8.h1: S=96, D=131, w=41, t=40, u=18, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 303, 320, 336, 351, 365, 378, 390, 401, 411, 420, 428, 435, 441, 446, 450, 453]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442]
private theorem hMF_h1 : cFastB 41 40 18 172 40 41 = 455 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 455 = 21 := by decide +kernel
private theorem hML_h1 : buildCMid 41 40 18 172 (nmin (131 + 1) 40) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 455 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 131 41 40 18 = (50753, 3825842, 1333527) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 96 41 40 18 80 52 0 = 537561 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 96 41 40 18 52 0 537561 = 1420207 := by decide +kernel
private theorem hTR_h1 : triRankFastB 96 131 41 40 18 = 1420207 := by
  apply triRankFastB_of_chunk
  rw [show 131 + 1 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 131 41 40 18 172 12 21 cML_h1 rIL_h1 455 40 173 0 0 = (603382, 9680041) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 131 41 40 18 172 12 21 cML_h1 rIL_h1 455 40 133 603382 9680041 = (1988352, 56644417) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 131 41 40 18 172 12 21 cML_h1 rIL_h1 455 40 93 1988352 56644417 = (2649012, 104229246) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 131 41 40 18 172 12 21 cML_h1 rIL_h1 455 40 53 2649012 104229246 = (2719446, 111542801) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 131 41 40 18 172 12 21 cML_h1 rIL_h1 455 40 13 2719446 111542801 = (2719446, 111542801) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 131 41 40 18 172 12 21 cML_h1 rIL_h1 455 13 0 2719446 111542801 = (2719446, 111542801) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 131 41 40 18 172 12 = (2719446, 111542801) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 41 + 172 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win8.lo win8.hi 2 (win8.h1) = true := by
  change rowCheck 3051 3275 2 ⟨96, 131, 41, 40, 18, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win8_ok : windowCheck win8 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
