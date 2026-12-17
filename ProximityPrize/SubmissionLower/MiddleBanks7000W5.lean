import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win5.o0: S=101, D=137, w=43, t=42, u=19, g=0, A=40036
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
private theorem row_o0_ok : rowCheck win5.lo win5.hi 1 (win5.ones 0) = true := by
  change rowCheck 2101 2450 1 ⟨101, 137, 43, 42, 19, 0, 40036⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win5.o1: S=112, D=152, w=48, t=48, u=20, g=1, A=40036
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 419, 438, 456, 473, 489, 504, 518, 531, 543, 554, 564, 573, 581, 588, 594, 599, 603, 606, 608]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597]
private theorem hMF_o1 : cFastB 48 48 20 200 48 48 = 609 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 609 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 48 48 20 200 (nmin (152 + 1) 48) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 609 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 152 48 48 20 = (78561, 6880888, 2407454) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 112 48 48 20 80 73 0 = 633166 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 112 48 48 20 73 0 633166 = 2575629 := by decide +kernel
private theorem hTR_o1 : triRankFastB 112 152 48 48 20 = 2575629 := by
  apply triRankFastB_of_chunk
  rw [show 152 + 1 = 80 + 73 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 152 48 48 20 200 1 24 cML_o1 rIL_o1 609 40 208 0 0 = (794101, 3988374) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 152 48 48 20 200 1 24 cML_o1 rIL_o1 609 40 168 794101 3988374 = (3504826, 42585264) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 152 48 48 20 200 1 24 cML_o1 rIL_o1 609 40 128 3504826 42585264 = (5480697, 133690175) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 152 48 48 20 200 1 24 cML_o1 rIL_o1 609 40 88 5480697 133690175 = (6483321, 218221681) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 152 48 48 20 200 1 24 cML_o1 rIL_o1 609 40 48 6483321 218221681 = (6659337, 238845441) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 152 48 48 20 200 1 24 cML_o1 rIL_o1 609 40 8 6659337 238845441 = (6659337, 238845441) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 152 48 48 20 200 1 24 cML_o1 rIL_o1 609 8 0 6659337 238845441 = (6659337, 238845441) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 152 48 48 20 200 1 = (6659337, 238845441) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 48 + 200 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win5.lo win5.hi 1 (win5.ones 1) = true := by
  change rowCheck 2101 2450 1 ⟨112, 152, 48, 48, 20, 1, 40036⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win5.o2: S=128, D=174, w=54, t=51, u=22, g=2, A=20018
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 528, 549, 569, 588, 606, 623, 639, 654, 668, 681, 693, 704, 714, 723, 731, 738, 744, 749]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747]
private theorem hMF_o2 : cFastB 54 51 22 228 51 54 = 753 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 753 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 54 51 22 228 (nmin (174 + 1) 51) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 753 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 174 54 51 22 = (111598, 11155075, 3827707) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 128 54 51 22 80 95 0 = 662328 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 128 54 51 22 80 15 662328 = 4106971 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 128 54 51 22 15 0 4106971 = 4186871 := by decide +kernel
private theorem hTR_o2 : triRankFastB 128 174 54 51 22 = 4186871 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 174 54 51 22 228 2 27 cML_o2 rIL_o2 753 40 242 0 0 = (919051, 5528794) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 174 54 51 22 228 2 27 cML_o2 rIL_o2 753 40 202 919051 5528794 = (4681620, 56997453) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 174 54 51 22 228 2 27 cML_o2 rIL_o2 753 40 162 4681620 56997453 = (7815119, 191193096) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 174 54 51 22 228 2 27 cML_o2 rIL_o2 753 40 122 7815119 191193096 = (9748979, 349198396) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 174 54 51 22 228 2 27 cML_o2 rIL_o2 753 40 82 9748979 349198396 = (10498905, 438110002) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 174 54 51 22 228 2 27 cML_o2 rIL_o2 753 40 42 10498905 438110002 = (10544225, 444908981) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 174 54 51 22 228 2 27 cML_o2 rIL_o2 753 40 2 10544225 444908981 = (10544225, 444908981) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 174 54 51 22 228 2 27 cML_o2 rIL_o2 753 2 0 10544225 444908981 = (10544225, 444908981) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 174 54 51 22 228 2 = (10544225, 444908981) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 54 + 228 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win5.lo win5.hi 1 (win5.ones 2) = true := by
  change rowCheck 2101 2450 1 ⟨128, 174, 54, 51, 22, 2, 20018⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win5.o3: S=130, D=177, w=55, t=55, u=24, g=3, A=23458
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 524, 547, 569, 590, 610, 629, 647, 664, 680, 695, 709, 722, 734, 745, 755, 764, 772, 779, 785, 790, 794, 797, 799]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794]
private theorem hMF_o3 : cFastB 55 55 24 232 55 55 = 800 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 800 = 28 := by decide +kernel
private theorem hML_o3 : buildCMid 55 55 24 232 (nmin (177 + 1) 55) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 800 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 177 55 55 24 = (120400, 12256000, 4254700) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 130 55 55 24 80 98 0 = 687645 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 130 55 55 24 80 18 687645 = 4434930 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 130 55 55 24 18 0 4434930 = 4568595 := by decide +kernel
private theorem hTR_o3 : triRankFastB 130 177 55 55 24 = 4568595 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 177 55 55 24 232 3 28 cML_o3 rIL_o3 800 40 247 0 0 = (930951, 6530823) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 177 55 55 24 232 3 28 cML_o3 rIL_o3 800 40 207 930951 6530823 = (4913280, 64089575) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 177 55 55 24 232 3 28 cML_o3 rIL_o3 800 40 167 4913280 64089575 = (8294953, 211271299) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 177 55 55 24 232 3 28 cML_o3 rIL_o3 800 40 127 8294953 211271299 = (10402793, 385001339) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 177 55 55 24 232 3 28 cML_o3 rIL_o3 800 40 87 10402793 385001339 = (11248568, 486060813) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 177 55 55 24 232 3 28 cML_o3 rIL_o3 800 40 47 11248568 486060813 = (11308982, 495190278) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 177 55 55 24 232 3 28 cML_o3 rIL_o3 800 40 7 11308982 495190278 = (11308982, 495190278) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 177 55 55 24 232 3 28 cML_o3 rIL_o3 800 7 0 11308982 495190278 = (11308982, 495190278) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 177 55 55 24 232 3 = (11308982, 495190278) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 55 + 232 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win5.lo win5.hi 1 (win5.ones 3) = true := by
  change rowCheck 2101 2450 1 ⟨130, 177, 55, 55, 24, 3, 23458⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win5.o4: S=136, D=185, w=59, t=59, u=26, g=4, A=38278
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900]
private theorem hMF_o4 : cFastB 59 59 26 244 59 59 = 918 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 918 = 30 := by decide +kernel
private theorem hML_o4 : buildCMid 59 59 26 244 (nmin (185 + 1) 59) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 918 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 185 59 59 26 = (143667, 15336261, 5449104) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 136 59 59 26 80 106 0 = 769962 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 136 59 59 26 80 26 769962 = 5297916 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 136 59 59 26 26 0 5297916 = 5682027 := by decide +kernel
private theorem hTR_o4 : triRankFastB 136 185 59 59 26 = 5682027 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 185 59 59 26 244 4 30 cML_o4 rIL_o4 918 40 263 0 0 = (972601, 7793847) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 185 59 59 26 244 4 30 cML_o4 rIL_o4 918 40 223 972601 7793847 = (5534875, 74168763) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 185 59 59 26 244 4 30 cML_o4 rIL_o4 918 40 183 5534875 74168763 = (9712346, 247960583) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 185 59 59 26 244 4 30 cML_o4 rIL_o4 918 40 143 9712346 247960583 = (12435466, 466879363) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 185 59 59 26 244 4 30 cML_o4 rIL_o4 918 40 103 12435466 466879363 = (13696111, 615918125) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 185 59 59 26 244 4 30 cML_o4 rIL_o4 918 40 63 13696111 615918125 = (13863969, 641263369) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 185 59 59 26 244 4 30 cML_o4 rIL_o4 918 40 23 13863969 641263369 = (13863969, 641263369) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 185 59 59 26 244 4 30 cML_o4 rIL_o4 918 23 0 13863969 641263369 = (13863969, 641263369) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 185 59 59 26 244 4 = (13863969, 641263369) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 59 + 244 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win5.lo win5.hi 1 (win5.ones 4) = true := by
  change rowCheck 2101 2450 1 ⟨136, 185, 59, 59, 26, 4, 38278⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win5.o5: S=146, D=198, w=63, t=63, u=27, g=5, A=38081
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 685, 711, 736, 760, 783, 805, 826, 846, 865, 883, 900, 916, 931, 945, 958, 970, 981, 991, 1000, 1008, 1015, 1021, 1026, 1030, 1033, 1035]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011]
private theorem hMF_o5 : cFastB 63 63 27 261 63 63 = 1036 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1036 = 32 := by decide +kernel
private theorem hML_o5 : buildCMid 63 63 27 261 (nmin (198 + 1) 63) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1036 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 198 63 63 27 = (173530, 19819716, 7011102) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 146 63 63 27 80 119 0 = 819472 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 146 63 63 27 80 39 819472 = 6177881 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 146 63 63 27 39 0 6177881 = 7398395 := by decide +kernel
private theorem hTR_o5 : triRankFastB 146 198 63 63 27 = 7398395 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 198 63 63 27 261 5 32 cML_o5 rIL_o5 1036 40 284 0 0 = (1044001, 9407116) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 198 63 63 27 261 5 32 cML_o5 rIL_o5 1036 40 244 1044001 9407116 = (6316816, 87599255) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 198 63 63 27 261 5 32 cML_o5 rIL_o5 1036 40 204 6316816 87599255 = (11565655, 297155895) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 198 63 63 27 261 5 32 cML_o5 rIL_o5 1036 40 164 11565655 297155895 = (15185535, 581416095) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 198 63 63 27 261 5 32 cML_o5 rIL_o5 1036 40 124 15185535 581416095 = (17147965, 811335674) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 198 63 63 27 261 5 32 cML_o5 rIL_o5 1036 40 84 17147965 811335674 = (17634065, 885401808) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 198 63 63 27 261 5 32 cML_o5 rIL_o5 1036 40 44 17634065 885401808 = (17636533, 885863424) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 198 63 63 27 261 5 32 cML_o5 rIL_o5 1036 40 4 17636533 885863424 = (17636533, 885863424) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 198 63 63 27 261 5 32 cML_o5 rIL_o5 1036 4 0 17636533 885863424 = (17636533, 885863424) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 198 63 63 27 261 5 = (17636533, 885863424) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 63 + 261 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win5.lo win5.hi 1 (win5.ones 5) = true := by
  change rowCheck 2101 2450 1 ⟨146, 198, 63, 63, 27, 5, 38081⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win5.o6: S=156, D=212, w=67, t=67, u=28, g=6, A=25679
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 696, 725, 754, 782, 809, 835, 860, 884, 907, 929, 950, 970, 989, 1007, 1024, 1040, 1055, 1069, 1082, 1094, 1105, 1115, 1124, 1132, 1139, 1145, 1150, 1154, 1157, 1159]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127]
private theorem hMF_o6 : cFastB 67 67 28 279 67 67 = 1160 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1160 = 34 := by decide +kernel
private theorem hML_o6 : buildCMid 67 67 28 279 (nmin (212 + 1) 67) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1160 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 212 67 67 28 = (208220, 25441120, 8925910) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 156 67 67 28 80 133 0 = 836321 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 156 67 67 28 80 53 836321 = 6731845 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 156 67 67 28 53 0 6731845 = 9467305 := by decide +kernel
private theorem hTR_o6 : triRankFastB 156 212 67 67 28 = 9467305 := by
  apply triRankFastB_of_chunk
  rw [show 212 + 1 = 80 + 133 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 133 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 212 67 67 28 279 6 34 cML_o6 rIL_o6 1160 40 306 0 0 = (1121351, 11222524) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 212 67 67 28 279 6 34 cML_o6 rIL_o6 1160 40 266 1121351 11222524 = (7132108, 102700742) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 212 67 67 28 279 6 34 cML_o6 rIL_o6 1160 40 226 7132108 102700742 = (13650197, 352433095) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 212 67 67 28 279 6 34 cML_o6 rIL_o6 1160 40 186 13650197 352433095 = (18363437, 713302295) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 212 67 67 28 279 6 34 cML_o6 rIL_o6 1160 40 146 18363437 713302295 = (21220677, 1043838695) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 212 67 67 28 279 6 34 cML_o6 rIL_o6 1160 40 106 21220677 1043838695 = (22281687, 1205873933) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 212 67 67 28 279 6 34 cML_o6 rIL_o6 1160 40 66 22281687 1205873933 = (22346235, 1217851344) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 212 67 67 28 279 6 34 cML_o6 rIL_o6 1160 40 26 22346235 1217851344 = (22346235, 1217851344) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 212 67 67 28 279 6 34 cML_o6 rIL_o6 1160 26 0 22346235 1217851344 = (22346235, 1217851344) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 212 67 67 28 279 6 = (22346235, 1217851344) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 67 + 279 = 40 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 306 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win5.lo win5.hi 1 (win5.ones 6) = true := by
  change rowCheck 2101 2450 1 ⟨156, 212, 67, 67, 28, 6, 25679⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win5.o7: S=164, D=222, w=70, t=70, u=30, g=7, A=29484
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 806, 836, 865, 893, 920, 946, 971, 995, 1018, 1040, 1061, 1081, 1100, 1118, 1135, 1151, 1166, 1180, 1193, 1205, 1216, 1226, 1235, 1243, 1250, 1256, 1261, 1265, 1268, 1270]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248]
private theorem hMF_o7 : cFastB 70 70 30 292 70 70 = 1271 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1271 = 35 := by decide +kernel
private theorem hML_o7 : buildCMid 70 70 30 292 (nmin (222 + 1) 70) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1271 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 222 70 70 30 = (238948, 30565008, 10735300) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 164 70 70 30 80 143 0 = 890261 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 164 70 70 30 80 63 890261 = 7223838 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 164 70 70 30 63 0 7223838 = 11482420 := by decide +kernel
private theorem hTR_o7 : triRankFastB 164 222 70 70 30 = 11482420 := by
  apply triRankFastB_of_chunk
  rw [show 222 + 1 = 80 + 143 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 143 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 222 70 70 30 292 7 35 cML_o7 rIL_o7 1271 40 322 0 0 = (1174901, 12931476) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 222 70 70 30 292 7 35 cML_o7 rIL_o7 1271 40 282 1174901 12931476 = (7735729, 116367662) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 222 70 70 30 292 7 35 cML_o7 rIL_o7 1271 40 242 7735729 116367662 = (15364976, 401274533) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 222 70 70 30 292 7 35 cML_o7 rIL_o7 1271 40 202 15364976 401274533 = (21033956, 828008553) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 222 70 70 30 292 7 35 cML_o7 rIL_o7 1271 40 162 21033956 828008553 = (24669336, 1244600173) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 222 70 70 30 292 7 35 cML_o7 rIL_o7 1271 40 122 24669336 1244600173 = (26291654, 1491910301) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 222 70 70 30 292 7 35 cML_o7 rIL_o7 1271 40 82 26291654 1491910301 = (26498221, 1530349232) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 222 70 70 30 292 7 35 cML_o7 rIL_o7 1271 40 42 26498221 1530349232 = (26498221, 1530349232) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 222 70 70 30 292 7 35 cML_o7 rIL_o7 1271 40 2 26498221 1530349232 = (26498221, 1530349232) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 222 70 70 30 292 7 35 cML_o7 rIL_o7 1271 2 0 26498221 1530349232 = (26498221, 1530349232) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 222 70 70 30 292 7 = (26498221, 1530349232) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 70 + 292 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win5.lo win5.hi 1 (win5.ones 7) = true := by
  change rowCheck 2101 2450 1 ⟨164, 222, 70, 70, 30, 7, 29484⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win5.o8: S=172, D=234, w=75, t=71, u=33, g=8, A=20377
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 867, 901, 934, 966, 997, 1027, 1056, 1084, 1111, 1137, 1162, 1186, 1209, 1231, 1252, 1272, 1291, 1309, 1326, 1342, 1357, 1371, 1384, 1396, 1407, 1417, 1426, 1434, 1441, 1447]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413]
private theorem hMF_o8 : cFastB 75 71 33 309 71 75 = 1452 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1452 = 38 := by decide +kernel
private theorem hML_o8 : buildCMid 75 71 33 309 (nmin (234 + 1) 71) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1452 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 234 75 71 33 = (287125, 38765536, 13813852) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 172 75 71 33 80 155 0 = 941880 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 172 75 71 33 80 75 941880 = 7788967 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 172 75 71 33 75 0 7788967 = 14343331 := by decide +kernel
private theorem hTR_o8 : triRankFastB 172 234 75 71 33 = 14343331 := by
  apply triRankFastB_of_chunk
  rw [show 234 + 1 = 80 + 155 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 155 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 234 75 71 33 309 8 38 cML_o8 rIL_o8 1452 40 344 0 0 = (1240351, 14890006) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 234 75 71 33 309 8 38 cML_o8 rIL_o8 1452 40 304 1240351 14890006 = (8466162, 132265312) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 234 75 71 33 309 8 38 cML_o8 rIL_o8 1452 40 264 8466162 132265312 = (17893698, 462075300) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 234 75 71 33 309 8 38 cML_o8 rIL_o8 1452 40 224 17893698 462075300 = (25126363, 983627497) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 234 75 71 33 309 8 38 cML_o8 rIL_o8 1452 40 184 25126363 983627497 = (30035883, 1531463157) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 234 75 71 33 309 8 38 cML_o8 rIL_o8 1452 40 144 30035883 1531463157 = (32624569, 1920139623) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 234 75 71 33 309 8 38 cML_o8 rIL_o8 1452 40 104 32624569 1920139623 = (33238399, 2034208623) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 234 75 71 33 309 8 38 cML_o8 rIL_o8 1452 40 64 33238399 2034208623 = (33241629, 2034925854) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 234 75 71 33 309 8 38 cML_o8 rIL_o8 1452 40 24 33241629 2034925854 = (33241629, 2034925854) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 234 75 71 33 309 8 38 cML_o8 rIL_o8 1452 24 0 33241629 2034925854 = (33241629, 2034925854) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 234 75 71 33 309 8 = (33241629, 2034925854) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 75 + 309 = 40 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 344 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win5.lo win5.hi 1 (win5.ones 8) = true := by
  change rowCheck 2101 2450 1 ⟨172, 234, 75, 71, 33, 8, 20377⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win5.o9: S=162, D=220, w=73, t=73, u=32, g=1, A=797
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
private theorem row_o9_ok : rowCheck win5.lo win5.hi 1 (win5.ones 9) = true := by
  change rowCheck 2101 2450 1 ⟨162, 220, 73, 73, 32, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win5.h0: S=47, D=64, w=19, t=19, u=8, g=1, A=77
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
private theorem row_h0_ok : rowCheck win5.lo win5.hi 2 (win5.h0) = true := by
  change rowCheck 2101 2450 2 ⟨47, 64, 19, 19, 8, 1, 77⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win5.h1: S=109, D=148, w=47, t=47, u=20, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570]
private theorem hMF_h1 : cFastB 47 47 20 195 47 47 = 588 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 588 = 24 := by decide +kernel
private theorem hML_h1 : buildCMid 47 47 20 195 (nmin (148 + 1) 47) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 588 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 148 47 47 20 = (73794, 6297872, 2218902) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 109 47 47 20 80 69 0 = 628793 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 109 47 47 20 69 0 628793 = 2351013 := by decide +kernel
private theorem hTR_h1 : triRankFastB 109 148 47 47 20 = 2351013 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 148 47 47 20 195 15 24 cML_h1 rIL_h1 588 40 202 0 0 = (687001, 13073786) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 148 47 47 20 195 15 24 cML_h1 rIL_h1 588 40 162 687001 13073786 = (2786966, 82911333) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 148 47 47 20 195 15 24 cML_h1 rIL_h1 588 40 122 2786966 82911333 = (4019086, 170427893) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 148 47 47 20 195 15 24 cML_h1 rIL_h1 588 40 82 4019086 170427893 = (4342906, 204843818) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 148 47 47 20 195 15 24 cML_h1 rIL_h1 588 40 42 4342906 204843818 = (4343134, 204876329) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 148 47 47 20 195 15 24 cML_h1 rIL_h1 588 40 2 4343134 204876329 = (4343134, 204876329) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 148 47 47 20 195 15 24 cML_h1 rIL_h1 588 2 0 4343134 204876329 = (4343134, 204876329) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 148 47 47 20 195 15 = (4343134, 204876329) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 47 + 195 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win5.lo win5.hi 2 (win5.h1) = true := by
  change rowCheck 2101 2450 2 ⟨109, 148, 47, 47, 20, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win5_ok : windowCheck win5 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
