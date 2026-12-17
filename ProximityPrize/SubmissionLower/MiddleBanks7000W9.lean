import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win9.o0: S=101, D=137, w=43, t=42, u=19, g=0, A=62565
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
private theorem row_o0_ok : rowCheck win9.lo win9.hi 1 (win9.ones 0) = true := by
  change rowCheck 3276 3475 1 ⟨101, 137, 43, 42, 19, 0, 62565⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win9.o1: S=116, D=157, w=50, t=50, u=21, g=1, A=68064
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
private theorem row_o1_ok : rowCheck win9.lo win9.hi 1 (win9.ones 1) = true := by
  change rowCheck 3276 3475 1 ⟨116, 157, 50, 50, 21, 1, 68064⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win9.o2: S=132, D=179, w=56, t=56, u=23, g=2, A=75458
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 563, 585, 606, 626, 645, 663, 680, 696, 711, 725, 738, 750, 761, 771, 780, 788, 795, 801, 806, 810, 813, 815]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803]
private theorem hMF_o2 : cFastB 56 56 23 235 56 56 = 816 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 816 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 56 56 23 235 (nmin (179 + 1) 56) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 816 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 179 56 56 23 = (124032, 12778492, 4432024) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 132 56 56 23 80 100 0 = 710755 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 132 56 56 23 80 20 710755 = 4618566 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 132 56 56 23 20 0 4618566 = 4799901 := by decide +kernel
private theorem hTR_o2 : triRankFastB 132 179 56 56 23 = 4799901 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 179 56 56 23 235 2 28 cML_o2 rIL_o2 816 40 251 0 0 = (948801, 5706489) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 179 56 56 23 235 2 28 cML_o2 rIL_o2 816 40 211 948801 5706489 = (5071601, 59359086) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 179 56 56 23 235 2 28 cML_o2 rIL_o2 816 40 171 5071601 59359086 = (8672452, 205105547) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 179 56 56 23 235 2 28 cML_o2 rIL_o2 816 40 131 8672452 205105547 = (10979572, 387900747) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 179 56 56 23 235 2 28 cML_o2 rIL_o2 816 40 91 10979572 387900747 = (11991267, 506009481) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 179 56 56 23 235 2 28 cML_o2 rIL_o2 816 40 51 11991267 506009481 = (12097862, 521875177) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 179 56 56 23 235 2 28 cML_o2 rIL_o2 816 40 11 12097862 521875177 = (12097862, 521875177) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 179 56 56 23 235 2 28 cML_o2 rIL_o2 816 11 0 12097862 521875177 = (12097862, 521875177) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 179 56 56 23 235 2 = (12097862, 521875177) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 56 + 235 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win9.lo win9.hi 1 (win9.ones 2) = true := by
  change rowCheck 3276 3475 1 ⟨132, 179, 56, 56, 23, 2, 75458⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win9.o3: S=142, D=193, w=61, t=61, u=26, g=3, A=36502
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 647, 672, 696, 719, 741, 762, 782, 801, 819, 836, 852, 867, 881, 894, 906, 917, 927, 936, 944, 951, 957, 962, 966, 969, 971]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943]
private theorem hMF_o3 : cFastB 61 61 26 254 61 61 = 972 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 972 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 61 61 26 254 (nmin (193 + 1) 61) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 972 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 193 61 61 26 = (158922, 17677602, 6213618) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 142 61 61 26 80 114 0 = 776298 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 142 61 61 26 80 34 776298 = 5751516 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 142 61 61 26 34 0 5751516 = 6579399 := by decide +kernel
private theorem hTR_o3 : triRankFastB 142 193 61 61 26 = 6579399 := by
  apply triRankFastB_of_chunk
  rw [show 193 + 1 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 193 61 61 26 254 3 31 cML_o3 rIL_o3 972 40 275 0 0 = (1026151, 7194647) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 193 61 61 26 254 3 31 cML_o3 rIL_o3 972 40 235 1026151 7194647 = (6035731, 72097515) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 193 61 61 26 254 3 31 cML_o3 rIL_o3 972 40 195 6035731 72097515 = (10889145, 255115936) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 193 61 61 26 254 3 31 cML_o3 rIL_o3 972 40 155 10889145 255115936 = (14218345, 508588016) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 193 61 61 26 254 3 31 cML_o3 rIL_o3 972 40 115 14218345 508588016 = (15992900, 711989430) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 193 61 61 26 254 3 31 cML_o3 rIL_o3 972 40 75 15992900 711989430 = (16407190, 773869308) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 193 61 61 26 254 3 31 cML_o3 rIL_o3 972 40 35 16407190 773869308 = (16408234, 774061851) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 193 61 61 26 254 3 31 cML_o3 rIL_o3 972 35 0 16408234 774061851 = (16408234, 774061851) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 193 61 61 26 254 3 = (16408234, 774061851) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 61 + 254 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win9.lo win9.hi 1 (win9.ones 3) = true := by
  change rowCheck 3276 3475 1 ⟨142, 193, 61, 61, 26, 3, 36502⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win9.o4: S=156, D=212, w=67, t=67, u=28, g=4, A=36433
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 696, 725, 754, 782, 809, 835, 860, 884, 907, 929, 950, 970, 989, 1007, 1024, 1040, 1055, 1069, 1082, 1094, 1105, 1115, 1124, 1132, 1139, 1145, 1150, 1154, 1157, 1159]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126]
private theorem hMF_o4 : cFastB 67 67 28 279 67 67 = 1160 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1160 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 67 67 28 279 (nmin (212 + 1) 67) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1160 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 212 67 67 28 = (208220, 25441120, 8925910) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 156 67 67 28 80 133 0 = 836321 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 156 67 67 28 80 53 836321 = 6731845 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 156 67 67 28 53 0 6731845 = 9467305 := by decide +kernel
private theorem hTR_o4 : triRankFastB 156 212 67 67 28 = 9467305 := by
  apply triRankFastB_of_chunk
  rw [show 212 + 1 = 80 + 133 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 133 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 212 67 67 28 279 4 34 cML_o4 rIL_o4 1160 40 306 0 0 = (1133251, 9074700) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 212 67 67 28 279 4 34 cML_o4 rIL_o4 1160 40 266 1133251 9074700 = (7222122, 88523248) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 212 67 67 28 279 4 34 cML_o4 rIL_o4 1160 40 226 7222122 88523248 = (13917587, 319844878) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 212 67 67 28 279 4 34 cML_o4 rIL_o4 1160 40 186 13917587 319844878 = (18835786, 674514170) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 212 67 67 28 279 4 34 cML_o4 rIL_o4 1160 40 146 18835786 674514170 = (21897986, 1015247370) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 212 67 67 28 279 4 34 cML_o4 rIL_o4 1160 40 106 21897986 1015247370 = (23145971, 1200650761) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 212 67 67 28 279 4 34 cML_o4 rIL_o4 1160 40 66 23145971 1200650761 = (23259196, 1221185043) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 212 67 67 28 279 4 34 cML_o4 rIL_o4 1160 40 26 23259196 1221185043 = (23259196, 1221185043) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 212 67 67 28 279 4 34 cML_o4 rIL_o4 1160 26 0 23259196 1221185043 = (23259196, 1221185043) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 212 67 67 28 279 4 = (23259196, 1221185043) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 67 + 279 = 40 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 306 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win9.lo win9.hi 1 (win9.ones 4) = true := by
  change rowCheck 3276 3475 1 ⟨156, 212, 67, 67, 28, 4, 36433⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win9.o5: S=164, D=223, w=72, t=72, u=32, g=5, A=29312
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 857, 888, 918, 947, 975, 1002, 1028, 1053, 1077, 1100, 1122, 1143, 1163, 1182, 1200, 1217, 1233, 1248, 1262, 1275, 1287, 1298, 1308, 1317, 1325, 1332, 1338, 1343, 1347, 1350, 1352]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324]
private theorem hMF_o5 : cFastB 72 72 32 295 72 72 = 1353 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1353 = 36 := by decide +kernel
private theorem hML_o5 : buildCMid 72 72 32 295 (nmin (223 + 1) 72) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1353 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 223 72 72 32 = (254364, 32784092, 11789844) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 164 72 72 32 80 144 0 = 942617 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 164 72 72 32 80 64 942617 = 7591057 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 164 72 72 32 64 0 7591057 = 12096611 := by decide +kernel
private theorem hTR_o5 : triRankFastB 164 223 72 72 32 = 12096611 := by
  apply triRankFastB_of_chunk
  rw [show 223 + 1 = 80 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 144 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 223 72 72 32 295 5 36 cML_o5 rIL_o5 1353 40 327 0 0 = (1192751, 10741841) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 223 72 72 32 295 5 36 cML_o5 rIL_o5 1353 40 287 1192751 10741841 = (8004587, 102057441) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 223 72 72 32 295 5 36 cML_o5 rIL_o5 1353 40 247 8004587 102057441 = (16418864, 371755995) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 223 72 72 32 295 5 36 cML_o5 rIL_o5 1353 40 207 16418864 371755995 = (22816100, 810170757) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 223 72 72 32 295 5 36 cML_o5 rIL_o5 1353 40 167 22816100 810170757 = (27049000, 1266778417) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 223 72 72 32 295 5 36 cML_o5 rIL_o5 1353 40 127 27049000 1266778417 = (29128681, 1570390162) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 223 72 72 32 295 5 36 cML_o5 rIL_o5 1353 40 87 29128681 1570390162 = (29519651, 1640963964) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 223 72 72 32 295 5 36 cML_o5 rIL_o5 1353 40 47 29519651 1640963964 = (29519680, 1640970350) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 223 72 72 32 295 5 36 cML_o5 rIL_o5 1353 40 7 29519680 1640970350 = (29519680, 1640970350) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 223 72 72 32 295 5 36 cML_o5 rIL_o5 1353 7 0 29519680 1640970350 = (29519680, 1640970350) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 223 72 72 32 295 5 = (29519680, 1640970350) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 72 + 295 = 40 + 327 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 327 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win9.lo win9.hi 1 (win9.ones 5) = true := by
  change rowCheck 3276 3475 1 ⟨164, 223, 72, 72, 32, 5, 29312⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win9.o6: S=182, D=248, w=79, t=75, u=34, g=6, A=24892
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 910, 945, 980, 1015, 1049, 1082, 1114, 1145, 1175, 1204, 1232, 1259, 1285, 1310, 1334, 1357, 1379, 1400, 1420, 1439, 1457, 1474, 1490, 1505, 1519, 1532, 1544, 1555, 1565, 1574, 1582, 1589, 1595]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577]
private theorem hMF_o6 : cFastB 79 75 34 327 75 79 = 1600 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1600 = 40 := by decide +kernel
private theorem hML_o6 : buildCMid 79 75 34 327 (nmin (248 + 1) 75) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1600 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 248 79 75 34 = (335575, 47982670, 16979200) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 182 79 75 34 80 169 0 = 955321 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 182 79 75 34 80 89 955321 = 8077145 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 182 79 75 34 80 9 8077145 = 17684085 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 182 79 75 34 9 0 17684085 = 17713125 := by decide +kernel
private theorem hTR_o6 : triRankFastB 182 248 79 75 34 = 17713125 := by
  apply triRankFastB_of_chunk
  rw [show 248 + 1 = 80 + 169 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 169 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 248 79 75 34 327 6 40 cML_o6 rIL_o6 1600 40 366 0 0 = (1335551, 13358728) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 248 79 75 34 327 6 40 cML_o6 rIL_o6 1600 40 326 1335551 13358728 = (9267011, 124792987) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 248 79 75 34 327 6 40 cML_o6 rIL_o6 1600 40 286 9267011 124792987 = (20815464, 460563176) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 248 79 75 34 327 6 40 cML_o6 rIL_o6 1600 40 246 20815464 460563176 = (30096484, 1051838309) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 248 79 75 34 327 6 40 cML_o6 rIL_o6 1600 40 206 30096484 1051838309 = (36822564, 1746009169) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 248 79 75 34 327 6 40 cML_o6 rIL_o6 1600 40 166 36822564 1746009169 = (40988644, 2338946429) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 248 79 75 34 327 6 40 cML_o6 rIL_o6 1600 40 126 40988644 2338946429 = (42684125, 2643712873) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 248 79 75 34 327 6 40 cML_o6 rIL_o6 1600 40 86 42684125 2643712873 = (42859955, 2681260418) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 248 79 75 34 327 6 40 cML_o6 rIL_o6 1600 40 46 42859955 2681260418 = (42859955, 2681260418) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 248 79 75 34 327 6 40 cML_o6 rIL_o6 1600 40 6 42859955 2681260418 = (42859955, 2681260418) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 248 79 75 34 327 6 40 cML_o6 rIL_o6 1600 6 0 42859955 2681260418 = (42859955, 2681260418) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 248 79 75 34 327 6 = (42859955, 2681260418) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 79 + 327 = 40 + 366 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 366 = 40 + 326 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 326 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win9.lo win9.hi 1 (win9.ones 6) = true := by
  change rowCheck 3276 3475 1 ⟨182, 248, 79, 75, 34, 6, 24892⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win9.o7: S=190, D=259, w=82, t=82, u=35, g=7, A=82129
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1026, 1062, 1098, 1133, 1167, 1200, 1232, 1263, 1293, 1322, 1350, 1377, 1403, 1428, 1452, 1475, 1497, 1518, 1538, 1557, 1575, 1592, 1608, 1623, 1637, 1650, 1662, 1673, 1683, 1692, 1700, 1707, 1713, 1718, 1722, 1725, 1727]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722]
private theorem hMF_o7 : cFastB 82 82 35 341 82 82 = 1728 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1728 = 41 := by decide +kernel
private theorem hML_o7 : buildCMid 82 82 35 341 (nmin (259 + 1) 82) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1728 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 259 82 82 35 = (378432, 56505744, 19918530) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 190 82 82 35 80 180 0 = 979548 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 190 82 82 35 80 100 979548 = 8344889 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 190 82 82 35 80 20 8344889 = 20567530 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 190 82 82 35 20 0 20567530 = 20838185 := by decide +kernel
private theorem hTR_o7 : triRankFastB 190 259 82 82 35 = 20838185 := by
  apply triRankFastB_of_chunk
  rw [show 259 + 1 = 80 + 180 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 180 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 259 82 82 35 341 7 41 cML_o7 rIL_o7 1728 40 383 0 0 = (1395051, 15347169) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 259 82 82 35 341 7 41 cML_o7 rIL_o7 1728 40 343 1395051 15347169 = (9732291, 140546391) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 259 82 82 35 341 7 41 cML_o7 rIL_o7 1728 40 303 9732291 140546391 = (22868942, 516001816) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 259 82 82 35 341 7 41 cML_o7 rIL_o7 1728 40 263 22868942 516001816 = (33633934, 1187578631) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 259 82 82 35 341 7 41 cML_o7 rIL_o7 1728 40 223 33633934 1187578631 = (41645894, 2003544151) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 259 82 82 35 341 7 41 cML_o7 rIL_o7 1728 40 183 41645894 2003544151 = (46893054, 2744383271) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 259 82 82 35 341 7 41 cML_o7 rIL_o7 1728 40 143 46893054 2744383271 = (49406515, 3195126523) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 259 82 82 35 341 7 41 cML_o7 rIL_o7 1728 40 103 49406515 3195126523 = (49871465, 3294882594) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 259 82 82 35 341 7 41 cML_o7 rIL_o7 1728 40 63 49871465 3294882594 = (49871525, 3294897921) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 259 82 82 35 341 7 41 cML_o7 rIL_o7 1728 40 23 49871525 3294897921 = (49871525, 3294897921) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 259 82 82 35 341 7 41 cML_o7 rIL_o7 1728 23 0 49871525 3294897921 = (49871525, 3294897921) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 259 82 82 35 341 7 = (49871525, 3294897921) := by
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
private theorem row_o7_ok : rowCheck win9.lo win9.hi 1 (win9.ones 7) = true := by
  change rowCheck 3276 3475 1 ⟨190, 259, 82, 82, 35, 7, 82129⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win9.o8: S=206, D=281, w=88, t=88, u=37, g=8, A=26244
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1045, 1083, 1121, 1159, 1197, 1235, 1273, 1310, 1346, 1381, 1415, 1448, 1480, 1511, 1541, 1570, 1598, 1625, 1651, 1676, 1700, 1723, 1745, 1766, 1786, 1805, 1823, 1840, 1856, 1871, 1885, 1898, 1910, 1921, 1931, 1940, 1948, 1955, 1961, 1966, 1970, 1973, 1975]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962]
private theorem hMF_o8 : cFastB 88 88 37 369 88 88 = 1976 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1976 = 44 := by decide +kernel
private theorem hML_o8 : buildCMid 88 88 37 369 (nmin (281 + 1) 88) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1976 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 281 88 88 37 = (470288, 76080446, 26535210) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 206 88 88 37 80 202 0 = 997998 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 206 88 88 37 80 122 997998 = 8720718 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 206 88 88 37 80 42 8720718 = 25779194 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 206 88 88 37 42 0 25779194 = 28096890 := by decide +kernel
private theorem hTR_o8 : triRankFastB 206 281 88 88 37 = 28096890 := by
  apply triRankFastB_of_chunk
  rw [show 281 + 1 = 80 + 202 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 202 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 281 88 88 37 369 8 44 cML_o8 rIL_o8 1976 40 417 0 0 = (1520001, 18238239) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 281 88 88 37 369 8 44 cML_o8 rIL_o8 1976 40 377 1520001 18238239 = (10691733, 164791370) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 281 88 88 37 369 8 44 cML_o8 rIL_o8 1976 40 337 10691733 164791370 = (27121794, 607410600) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 281 88 88 37 369 8 44 cML_o8 rIL_o8 1976 40 297 27121794 607410600 = (41265285, 1433251767) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 281 88 88 37 369 8 44 cML_o8 rIL_o8 1976 40 257 41265285 1433251767 = (52285565, 2508407007) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 281 88 88 37 369 8 44 cML_o8 rIL_o8 1976 40 217 52285565 2508407007 = (60144245, 3586259847) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 281 88 88 37 369 8 44 cML_o8 rIL_o8 1976 40 177 60144245 3586259847 = (64841475, 4413912081) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 281 88 88 37 369 8 44 cML_o8 rIL_o8 1976 40 137 64841475 4413912081 = (66590395, 4787652714) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 281 88 88 37 369 8 44 cML_o8 rIL_o8 1976 40 97 66590395 4787652714 = (66733643, 4823212649) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 281 88 88 37 369 8 44 cML_o8 rIL_o8 1976 40 57 66733643 4823212649 = (66733643, 4823212649) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 281 88 88 37 369 8 44 cML_o8 rIL_o8 1976 40 17 66733643 4823212649 = (66733643, 4823212649) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 281 88 88 37 369 8 44 cML_o8 rIL_o8 1976 17 0 66733643 4823212649 = (66733643, 4823212649) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 281 88 88 37 369 8 = (66733643, 4823212649) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 88 + 369 = 40 + 417 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 417 = 40 + 377 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 377 = 40 + 337 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 337 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win9.lo win9.hi 1 (win9.ones 8) = true := by
  change rowCheck 3276 3475 1 ⟨206, 281, 88, 88, 37, 8, 26244⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win9.o9: S=162, D=220, w=73, t=73, u=32, g=1, A=797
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
private theorem row_o9_ok : rowCheck win9.lo win9.hi 1 (win9.ones 9) = true := by
  change rowCheck 3276 3475 1 ⟨162, 220, 73, 73, 32, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win9.h0: S=36, D=49, w=14, t=14, u=6, g=1, A=66
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_h0 : cFastB 14 14 6 63 14 14 = 63 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 14 14 6 63 (nmin (49 + 1) 14) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 63 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 49 14 14 6 = (2709, 75516, 24010) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 36 14 14 6 50 0 0 = 29393 := by decide +kernel
private theorem hTR_h0 : triRankFastB 36 49 14 14 6 = 29393 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 49 14 14 6 63 1 7 cML_h0 rIL_h0 63 40 37 0 0 = (60484, 620645) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 49 14 14 6 63 1 7 cML_h0 rIL_h0 63 37 0 60484 620645 = (69177, 903569) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 49 14 14 6 63 1 = (69177, 903569) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 14 + 63 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win9.lo win9.hi 2 (win9.h0) = true := by
  change rowCheck 3276 3475 2 ⟨36, 49, 14, 14, 6, 1, 66⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win9.h1: S=95, D=129, w=41, t=40, u=18, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 303, 320, 336, 351, 365, 378, 390, 401, 411, 420, 428, 435, 441, 446, 450, 453]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442]
private theorem hMF_h1 : cFastB 41 40 18 170 40 41 = 455 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 455 = 21 := by decide +kernel
private theorem hML_h1 : buildCMid 41 40 18 170 (nmin (129 + 1) 40) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 455 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 129 41 40 18 = (49843, 3707087, 1308985) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 95 41 40 18 80 50 0 = 558011 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 95 41 40 18 50 0 558011 = 1385809 := by decide +kernel
private theorem hTR_h1 : triRankFastB 95 129 41 40 18 = 1385809 := by
  apply triRankFastB_of_chunk
  rw [show 129 + 1 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 129 41 40 18 170 12 21 cML_h1 rIL_h1 455 40 171 0 0 = (591488, 9490001) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 129 41 40 18 170 12 21 cML_h1 rIL_h1 455 40 131 591488 9490001 = (1940094, 55167695) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 129 41 40 18 170 12 21 cML_h1 rIL_h1 455 40 91 1940094 55167695 = (2564359, 100013999) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 129 41 40 18 170 12 21 cML_h1 rIL_h1 455 40 51 2564359 100013999 = (2620865, 105859415) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 129 41 40 18 170 12 21 cML_h1 rIL_h1 455 40 11 2620865 105859415 = (2620865, 105859415) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 129 41 40 18 170 12 21 cML_h1 rIL_h1 455 11 0 2620865 105859415 = (2620865, 105859415) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 129 41 40 18 170 12 = (2620865, 105859415) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 41 + 170 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win9.lo win9.hi 2 (win9.h1) = true := by
  change rowCheck 3276 3475 2 ⟨95, 129, 41, 40, 18, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win9_ok : windowCheck win9 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
