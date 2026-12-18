import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win5.o0: S=105, D=143, w=45, t=45, u=20, g=0, A=280865
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543, 545]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529]
private theorem hMF_o0 : cFastB 45 45 20 188 45 45 = 546 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 546 = 23 := by decide +kernel
private theorem hML_o0 : buildCMid 45 45 20 188 (nmin (143 + 1) 45) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 546 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 143 45 45 20 = (66339, 5464186, 1918175) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 105 45 45 20 80 64 0 = 595365 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 105 45 45 20 64 0 595365 = 2031264 := by decide +kernel
private theorem hTR_o0 : triRankFastB 105 143 45 45 20 = 2031264 := by
  apply triRankFastB_of_chunk
  rw [show 143 + 1 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 193 0 0 = (746501, 3005161) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 153 746501 3005161 = (3060967, 34841203) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 113 3060967 34841203 = (4658632, 108876328) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 73 4658632 108876328 = (5385152, 169872716) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 33 5385152 169872716 = (5463356, 178882071) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 33 0 5463356 178882071 = (5463356, 178882071) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 143 45 45 20 188 0 = (5463356, 178882071) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 45 + 188 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win5.lo win5.hi 1 (win5.ones 0) = true := by
  change rowCheck 1431 1600 1 ⟨105, 143, 45, 45, 20, 0, 280865⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win5.o1: S=111, D=151, w=48, t=48, u=23, g=1, A=43883
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 371, 393, 414, 434, 453, 471, 488, 504, 519, 533, 546, 558, 569, 579, 588, 596, 603, 609, 614, 618, 621, 623]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622]
private theorem hMF_o1 : cFastB 48 48 23 199 48 48 = 624 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 624 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 48 48 23 199 (nmin (151 + 1) 48) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 624 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 151 48 48 23 = (79872, 6956300, 2476056) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 111 48 48 23 80 72 0 = 648656 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 111 48 48 23 72 0 648656 = 2583267 := by decide +kernel
private theorem hTR_o1 : triRankFastB 111 151 48 48 23 = 2583267 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 151 48 48 23 199 1 24 cML_o1 rIL_o1 624 40 207 0 0 = (788151, 3958785) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 151 48 48 23 199 1 24 cML_o1 rIL_o1 624 40 167 788151 3958785 = (3539871, 42408342) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 151 48 48 23 199 1 24 cML_o1 rIL_o1 624 40 127 3539871 42408342 = (5549331, 134170666) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 151 48 48 23 199 1 24 cML_o1 rIL_o1 624 40 87 5549331 134170666 = (6561706, 219003505) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 151 48 48 23 199 1 24 cML_o1 rIL_o1 624 40 47 6561706 219003505 = (6735081, 239194919) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 151 48 48 23 199 1 24 cML_o1 rIL_o1 624 40 7 6735081 239194919 = (6735081, 239194919) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 151 48 48 23 199 1 24 cML_o1 rIL_o1 624 7 0 6735081 239194919 = (6735081, 239194919) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 151 48 48 23 199 1 = (6735081, 239194919) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 48 + 199 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win5.lo win5.hi 1 (win5.ones 1) = true := by
  change rowCheck 1431 1600 1 ⟨111, 151, 48, 48, 23, 1, 43883⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win5.o2: S=118, D=161, w=51, t=50, u=24, g=2, A=40198
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 424, 447, 469, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693]
private theorem hMF_o2 : cFastB 51 50 24 212 50 51 = 699 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 699 = 26 := by decide +kernel
private theorem hML_o2 : buildCMid 51 50 24 212 (nmin (161 + 1) 50) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 699 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 161 51 50 24 = (95439, 8857234, 3140489) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 118 51 50 24 80 82 0 = 668208 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 118 51 50 24 80 2 668208 = 3269032 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 118 51 50 24 2 0 3269032 = 3269501 := by decide +kernel
private theorem hTR_o2 : triRankFastB 118 161 51 50 24 = 3269501 := by
  apply triRankFastB_of_chunk
  rw [show 161 + 1 = 80 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 82 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 161 51 50 24 212 2 26 cML_o2 rIL_o2 699 40 223 0 0 = (841701, 5066787) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 161 51 50 24 212 2 26 cML_o2 rIL_o2 699 40 183 841701 5066787 = (4075569, 51401836) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 161 51 50 24 212 2 26 cML_o2 rIL_o2 699 40 143 4075569 51401836 = (6586864, 164673142) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 161 51 50 24 212 2 26 cML_o2 rIL_o2 699 40 103 6586864 164673142 = (7981804, 281392542) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 161 51 50 24 212 2 26 cML_o2 rIL_o2 699 40 63 7981804 281392542 = (8343564, 324220713) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 161 51 50 24 212 2 26 cML_o2 rIL_o2 699 40 23 8343564 324220713 = (8345164, 324462979) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 161 51 50 24 212 2 26 cML_o2 rIL_o2 699 23 0 8345164 324462979 = (8345164, 324462979) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 161 51 50 24 212 2 = (8345164, 324462979) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 51 + 212 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win5.lo win5.hi 1 (win5.ones 2) = true := by
  change rowCheck 1431 1600 1 ⟨118, 161, 51, 50, 24, 2, 40198⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win5.o3: S=128, D=174, w=55, t=55, u=26, g=3, A=2247
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794]
private theorem hMF_o3 : cFastB 55 55 26 229 55 55 = 810 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem hML_o3 : buildCMid 55 55 26 229 (nmin (174 + 1) 55) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 810 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 174 55 55 26 = (119475, 11982195, 4245705) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 128 55 55 26 80 95 0 = 723764 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 128 55 55 26 80 15 723764 = 4379855 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 128 55 55 26 15 0 4379855 = 4459755 := by decide +kernel
private theorem hTR_o3 : triRankFastB 128 174 55 55 26 = 4459755 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 174 55 55 26 229 3 28 cML_o3 rIL_o3 810 40 244 0 0 = (913101, 6406356) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 174 55 55 26 229 3 28 cML_o3 rIL_o3 810 40 204 913101 6406356 = (4847906, 62782104) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 174 55 55 26 229 3 28 cML_o3 rIL_o3 810 40 164 4847906 62782104 = (8182002, 206959899) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 174 55 55 26 229 3 28 cML_o3 rIL_o3 810 40 124 8182002 206959899 = (10226442, 374733119) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 174 55 55 26 229 3 28 cML_o3 rIL_o3 810 40 84 10226442 374733119 = (11001537, 466818447) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 174 55 55 26 229 3 28 cML_o3 rIL_o3 810 40 44 11001537 466818447 = (11045053, 473357959) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 174 55 55 26 229 3 28 cML_o3 rIL_o3 810 40 4 11045053 473357959 = (11045053, 473357959) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 174 55 55 26 229 3 28 cML_o3 rIL_o3 810 4 0 11045053 473357959 = (11045053, 473357959) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 174 55 55 26 229 3 = (11045053, 473357959) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 55 + 229 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win5.lo win5.hi 1 (win5.ones 3) = true := by
  change rowCheck 1431 1600 1 ⟨128, 174, 55, 55, 26, 3, 2247⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win5.o4: S=148, D=201, w=64, t=63, u=32, g=4, A=712
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 593, 624, 654, 683, 711, 738, 764, 789, 813, 836, 858, 879, 899, 918, 936, 953, 969, 984, 998, 1011, 1023, 1034, 1044, 1053, 1061, 1068, 1074, 1079, 1083, 1086]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059]
private theorem hMF_o4 : cFastB 64 63 32 265 63 64 = 1088 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1088 = 32 := by decide +kernel
private theorem hML_o4 : buildCMid 64 63 32 265 (nmin (201 + 1) 63) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1088 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 201 64 63 32 = (184992, 21450624, 7662656) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 148 64 63 32 80 122 0 = 840572 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 148 64 63 32 80 42 840572 = 6460552 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 148 64 63 32 42 0 6460552 = 7977441 := by decide +kernel
private theorem hTR_o4 : triRankFastB 148 201 64 63 32 = 7977441 := by
  apply triRankFastB_of_chunk
  rw [show 201 + 1 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 201 64 63 32 265 4 32 cML_o4 rIL_o4 1088 40 289 0 0 = (1067801, 8552871) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 201 64 63 32 265 4 32 cML_o4 rIL_o4 1088 40 249 1067801 8552871 = (6627115, 82795633) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 201 64 63 32 265 4 32 cML_o4 rIL_o4 1088 40 209 6627115 82795633 = (12395881, 293988262) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 201 64 63 32 265 4 32 cML_o4 rIL_o4 1088 40 169 12395881 293988262 = (16469841, 598741502) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 201 64 63 32 265 4 32 cML_o4 rIL_o4 1088 40 129 16469841 598741502 = (18803006, 863793022) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 201 64 63 32 265 4 32 cML_o4 rIL_o4 1088 40 89 18803006 863793022 = (19517646, 970655039) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 201 64 63 32 265 4 32 cML_o4 rIL_o4 1088 40 49 19517646 970655039 = (19534922, 973805487) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 201 64 63 32 265 4 32 cML_o4 rIL_o4 1088 40 9 19534922 973805487 = (19534922, 973805487) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 201 64 63 32 265 4 32 cML_o4 rIL_o4 1088 9 0 19534922 973805487 = (19534922, 973805487) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 201 64 63 32 265 4 = (19534922, 973805487) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 64 + 265 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win5.lo win5.hi 1 (win5.ones 4) = true := by
  change rowCheck 1431 1600 1 ⟨148, 201, 64, 63, 32, 4, 712⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win5.o5: S=161, D=218, w=70, t=70, u=35, g=5, A=591
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 701, 735, 768, 800, 831, 861, 890, 918, 945, 971, 996, 1020, 1043, 1065, 1086, 1106, 1125, 1143, 1160, 1176, 1191, 1205, 1218, 1230, 1241, 1251, 1260, 1268, 1275, 1281, 1286, 1290, 1293, 1295]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287]
private theorem hMF_o5 : cFastB 70 70 35 288 70 70 = 1296 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1296 = 36 := by decide +kernel
private theorem hML_o5 : buildCMid 70 70 35 288 (nmin (218 + 1) 70) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1296 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 218 70 70 35 = (238464, 30025836, 10809960) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 161 70 70 35 80 139 0 = 943874 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 161 70 70 35 80 59 943874 = 7478136 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 161 70 70 35 59 0 7478136 = 11207861 := by decide +kernel
private theorem hTR_o5 : triRankFastB 161 218 70 70 35 = 11207861 := by
  apply triRankFastB_of_chunk
  rw [show 218 + 1 = 80 + 139 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 139 = 80 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 218 70 70 35 288 5 36 cML_o5 rIL_o5 1296 40 318 0 0 = (1163001, 10474896) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 218 70 70 35 288 5 36 cML_o5 rIL_o5 1296 40 278 1163001 10474896 = (7712471, 99224783) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 218 70 70 35 288 5 36 cML_o5 rIL_o5 1296 40 238 7712471 99224783 = (15492115, 358635152) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 218 70 70 35 288 5 36 cML_o5 rIL_o5 1296 40 198 15492115 358635152 = (21309008, 768410904) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 218 70 70 35 288 5 36 cML_o5 rIL_o5 1296 40 158 21309008 768410904 = (25052408, 1179049704) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 218 70 70 35 288 5 36 cML_o5 rIL_o5 1296 40 118 25052408 1179049704 = (26746568, 1428793105) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 218 70 70 35 288 5 36 cML_o5 rIL_o5 1296 40 78 26746568 1428793105 = (26981534, 1471297208) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 218 70 70 35 288 5 36 cML_o5 rIL_o5 1296 40 38 26981534 1471297208 = (26981534, 1471297208) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 218 70 70 35 288 5 36 cML_o5 rIL_o5 1296 38 0 26981534 1471297208 = (26981534, 1471297208) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 218 70 70 35 288 5 = (26981534, 1471297208) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 70 + 288 = 40 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 318 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win5.lo win5.hi 1 (win5.ones 5) = true := by
  change rowCheck 1431 1600 1 ⟨161, 218, 70, 70, 35, 5, 591⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win5.o6: S=179, D=244, w=79, t=77, u=38, g=6, A=491
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 935, 972, 1008, 1043, 1077, 1110, 1142, 1173, 1203, 1232, 1260, 1287, 1313, 1338, 1362, 1385, 1407, 1428, 1448, 1467, 1485, 1502, 1518, 1533, 1547, 1560, 1572, 1583, 1593, 1602, 1610, 1617, 1623, 1628, 1632]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618]
private theorem hMF_o6 : cFastB 79 77 38 323 77 79 = 1635 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1635 = 40 := by decide +kernel
private theorem hML_o6 : buildCMid 79 77 38 323 (nmin (244 + 1) 77) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1635 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 244 79 77 38 = (336109, 47409678, 17173824) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 179 79 77 38 80 165 0 = 1020887 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 179 79 77 38 80 85 1020887 = 8413421 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 179 79 77 38 80 5 8413421 = 17367894 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 179 79 77 38 5 0 17367894 = 17374054 := by decide +kernel
private theorem hTR_o6 : triRankFastB 179 244 79 77 38 = 17374054 := by
  apply triRankFastB_of_chunk
  rw [show 244 + 1 = 80 + 165 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 165 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 244 79 77 38 323 6 40 cML_o6 rIL_o6 1635 40 362 0 0 = (1311751, 13121372) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 244 79 77 38 323 6 40 cML_o6 rIL_o6 1635 40 322 1311751 13121372 = (9115107, 122410122) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 244 79 77 38 323 6 40 cML_o6 rIL_o6 1635 40 282 9115107 122410122 = (20678319, 452387336) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 244 79 77 38 323 6 40 cML_o6 rIL_o6 1635 40 242 20678319 452387336 = (29935419, 1035325165) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 244 79 77 38 323 6 40 cML_o6 rIL_o6 1635 40 202 29935419 1035325165 = (36583279, 1716087685) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 244 79 77 38 323 6 40 cML_o6 rIL_o6 1635 40 162 36583279 1716087685 = (40615140, 2286264769) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 244 79 77 38 323 6 40 cML_o6 rIL_o6 1635 40 122 40615140 2286264769 = (42159435, 2562034960) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 244 79 77 38 323 6 40 cML_o6 rIL_o6 1635 40 82 42159435 2562034960 = (42289166, 2589558432) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 244 79 77 38 323 6 40 cML_o6 rIL_o6 1635 40 42 42289166 2589558432 = (42289166, 2589558432) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 244 79 77 38 323 6 40 cML_o6 rIL_o6 1635 40 2 42289166 2589558432 = (42289166, 2589558432) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 244 79 77 38 323 6 40 cML_o6 rIL_o6 1635 2 0 42289166 2589558432 = (42289166, 2589558432) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 244 79 77 38 323 6 = (42289166, 2589558432) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 79 + 323 = 40 + 362 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 362 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win5.lo win5.hi 1 (win5.ones 6) = true := by
  change rowCheck 1431 1600 1 ⟨179, 244, 79, 77, 38, 6, 491⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win5.o7: S=208, D=285, w=96, t=95, u=45, g=7, A=441
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1127, 1173, 1219, 1265, 1311, 1357, 1402, 1446, 1489, 1531, 1572, 1612, 1651, 1689, 1726, 1762, 1797, 1831, 1864, 1896, 1927, 1957, 1986, 2014, 2041, 2067, 2092, 2116, 2139, 2161, 2182, 2202, 2221, 2239, 2256, 2272, 2287, 2301, 2314, 2326, 2337, 2347, 2356, 2364, 2371, 2377, 2382, 2386, 2389]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366]
private theorem hMF_o7 : cFastB 96 95 45 381 95 96 = 2391 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2391 = 48 := by decide +kernel
private theorem hML_o7 : buildCMid 96 95 45 381 (nmin (285 + 1) 95) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2391 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 285 96 95 45 = (569106, 94271395, 35297570) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 208 96 95 45 80 206 0 = 1308964 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 208 96 95 45 80 126 1308964 = 10522091 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 208 96 95 45 80 46 10522091 = 30655296 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 208 96 95 45 46 0 30655296 = 33669124 := by decide +kernel
private theorem hTR_o7 : triRankFastB 208 285 96 95 45 = 33669124 := by
  apply triRankFastB_of_chunk
  rw [show 285 + 1 = 80 + 206 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 206 = 80 + 126 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 126 = 80 + 46 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 285 96 95 45 381 7 48 cML_o7 rIL_o7 2391 40 437 0 0 = (1549751, 17044683) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 285 96 95 45 381 7 48 cML_o7 rIL_o7 2391 40 397 1549751 17044683 = (10920391, 157322913) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 285 96 95 45 381 7 48 cML_o7 rIL_o7 2391 40 357 10920391 157322913 = (30360356, 594231757) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 285 96 95 45 381 7 48 cML_o7 rIL_o7 2391 40 317 30360356 594231757 = (48459826, 1467753458) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 285 96 95 45 381 7 48 cML_o7 rIL_o7 2391 40 277 48459826 1467753458 = (62922338, 2707456674) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 285 96 95 45 381 7 48 cML_o7 rIL_o7 2391 40 237 62922338 2707456674 = (73560358, 4040515094) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 285 96 95 45 381 7 48 cML_o7 rIL_o7 2391 40 197 73560358 4040515094 = (80372779, 5161021701) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 285 96 95 45 381 7 48 cML_o7 rIL_o7 2391 40 157 80372779 5161021701 = (83495174, 5793019558) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 285 96 95 45 381 7 48 cML_o7 rIL_o7 2391 40 117 83495174 5793019558 = (84063604, 5928413047) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 285 96 95 45 381 7 48 cML_o7 rIL_o7 2391 40 77 84063604 5928413047 = (84063728, 5928447814) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 285 96 95 45 381 7 48 cML_o7 rIL_o7 2391 40 37 84063728 5928447814 = (84063728, 5928447814) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 285 96 95 45 381 7 48 cML_o7 rIL_o7 2391 37 0 84063728 5928447814 = (84063728, 5928447814) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 285 96 95 45 381 7 = (84063728, 5928447814) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 96 + 381 = 40 + 437 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 437 = 40 + 397 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 397 = 40 + 357 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 357 = 40 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 317 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win5.lo win5.hi 1 (win5.ones 7) = true := by
  change rowCheck 1431 1600 1 ⟨208, 285, 96, 95, 45, 7, 441⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win5.o8: S=156, D=212, w=66, t=66, u=28, g=8, A=14184
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 696, 725, 753, 780, 806, 831, 855, 878, 900, 921, 941, 960, 978, 995, 1011, 1026, 1040, 1053, 1065, 1076, 1086, 1095, 1103, 1110, 1116, 1121, 1125, 1128, 1130]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117]
private theorem hMF_o8 : cFastB 66 66 28 278 66 66 = 1131 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1131 = 33 := by decide +kernel
private theorem hML_o8 : buildCMid 66 66 28 278 (nmin (212 + 1) 66) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1131 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 212 66 66 28 = (203580, 24827335, 8615030) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 156 66 66 28 80 133 0 = 802558 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 156 66 66 28 80 53 802558 = 6556235 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 156 66 66 28 53 0 6556235 = 9280320 := by decide +kernel
private theorem hTR_o8 : triRankFastB 156 212 66 66 28 = 9280320 := by
  apply triRankFastB_of_chunk
  rw [show 212 + 1 = 80 + 133 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 133 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 212 66 66 28 278 8 33 cML_o8 rIL_o8 1131 40 304 0 0 = (1109451, 13322748) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 212 66 66 28 278 8 33 cML_o8 rIL_o8 1131 40 264 1109451 13322748 = (6982257, 116344325) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 212 66 66 28 278 8 33 cML_o8 rIL_o8 1131 40 224 6982257 116344325 = (13157347, 380174171) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 212 66 66 28 278 8 33 cML_o8 rIL_o8 1131 40 184 13157347 380174171 = (17548807, 738551551) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 212 66 66 28 278 8 33 cML_o8 rIL_o8 1131 40 144 17548807 738551551 = (20130667, 1050133731) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 212 66 66 28 278 8 33 cML_o8 rIL_o8 1131 40 104 20130667 1050133731 = (20984152, 1184441381) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 212 66 66 28 278 8 33 cML_o8 rIL_o8 1131 40 64 20984152 1184441381 = (21013138, 1189965558) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 212 66 66 28 278 8 33 cML_o8 rIL_o8 1131 40 24 21013138 1189965558 = (21013138, 1189965558) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 212 66 66 28 278 8 33 cML_o8 rIL_o8 1131 24 0 21013138 1189965558 = (21013138, 1189965558) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 212 66 66 28 278 8 = (21013138, 1189965558) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 66 + 278 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win5.lo win5.hi 1 (win5.ones 8) = true := by
  change rowCheck 1431 1600 1 ⟨156, 212, 66, 66, 28, 8, 14184⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win5.o9: S=123, D=167, w=53, t=53, u=24, g=1, A=779
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726]
private theorem hMF_o9 : cFastB 53 53 24 220 53 53 = 750 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_o9 : buildCMid 53 53 24 220 (nmin (167 + 1) 53) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 750 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 167 53 53 24 = (106125, 10220000, 3622725) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 123 53 53 24 80 88 0 = 706242 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 123 53 53 24 80 8 706242 = 3797461 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 123 53 53 24 8 0 3797461 = 3811591 := by decide +kernel
private theorem hTR_o9 : triRankFastB 123 167 53 53 24 = 3811591 := by
  apply triRankFastB_of_chunk
  rw [show 167 + 1 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 167 53 53 24 220 1 27 cML_o9 rIL_o9 750 40 233 0 0 = (883351, 4432209) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 167 53 53 24 220 1 27 cML_o9 rIL_o9 750 40 193 883351 4432209 = (4493065, 48909620) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 167 53 53 24 220 1 27 cML_o9 rIL_o9 750 40 153 4493065 48909620 = (7477831, 170044824) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 167 53 53 24 220 1 27 cML_o9 rIL_o9 750 40 113 7477831 170044824 = (9269791, 312025124) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 167 53 53 24 220 1 27 cML_o9 rIL_o9 750 40 73 9269791 312025124 = (9898896, 384685764) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 167 53 53 24 220 1 27 cML_o9 rIL_o9 750 40 33 9898896 384685764 = (9922884, 388206793) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 167 53 53 24 220 1 27 cML_o9 rIL_o9 750 33 0 9922884 388206793 = (9922884, 388206793) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 167 53 53 24 220 1 = (9922884, 388206793) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 53 + 220 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  exact hPK_o9_6
private theorem row_o9_ok : rowCheck win5.lo win5.hi 1 (win5.ones 9) = true := by
  change rowCheck 1431 1600 1 ⟨123, 167, 53, 53, 24, 1, 779⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win5.h0: S=62, D=84, w=26, t=25, u=12, g=1, A=81
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193]
private theorem hMF_h0 : cFastB 26 25 12 110 25 26 = 194 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 194 = 13 := by decide +kernel
private theorem hML_h0 : buildCMid 26 25 12 110 (nmin (84 + 1) 25) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 194 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 84 26 25 12 = (13981, 674510, 232648) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 62 26 25 12 80 5 0 = 254973 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 62 26 25 12 5 0 254973 = 257038 := by decide +kernel
private theorem hTR_h0 : triRankFastB 62 84 26 25 12 = 257038 := by
  apply triRankFastB_of_chunk
  rw [show 84 + 1 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 84 26 25 12 110 1 13 cML_h0 rIL_h0 194 40 96 0 0 = (297018, 1931853) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 84 26 25 12 110 1 13 cML_h0 rIL_h0 194 40 56 297018 1931853 = (599289, 10883553) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 84 26 25 12 110 1 13 cML_h0 rIL_h0 194 40 16 599289 10883553 = (638101, 13223245) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 84 26 25 12 110 1 13 cML_h0 rIL_h0 194 16 0 638101 13223245 = (638101, 13223245) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 84 26 25 12 110 1 = (638101, 13223245) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 26 + 110 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win5.lo win5.hi 2 (win5.h0) = true := by
  change rowCheck 1431 1600 2 ⟨62, 84, 26, 25, 12, 1, 81⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win5.h1: S=122, D=166, w=53, t=53, u=24, g=17, A=161
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731]
private theorem hMF_h1 : cFastB 53 53 24 219 53 53 = 750 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_h1 : buildCMid 53 53 24 219 (nmin (166 + 1) 53) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 17 750 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 166 53 53 24 = (105375, 10094750, 3596450) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 122 53 53 24 80 87 0 = 706242 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 122 53 53 24 80 7 706242 = 3729346 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 122 53 53 24 7 0 3729346 = 3739216 := by decide +kernel
private theorem hTR_h1 : triRankFastB 122 166 53 53 24 = 3739216 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 166 53 53 24 219 17 27 cML_h1 rIL_h1 750 40 232 0 0 = (782201, 16444412) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 166 53 53 24 219 17 27 cML_h1 rIL_h1 750 40 192 782201 16444412 = (3802718, 113386207) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 166 53 53 24 219 17 27 cML_h1 rIL_h1 750 40 152 3802718 113386207 = (5929638, 258305307) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 166 53 53 24 219 17 27 cML_h1 rIL_h1 750 40 112 5929638 258305307 = (6857473, 356885329) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 166 53 53 24 219 17 27 cML_h1 rIL_h1 750 40 72 6857473 356885329 = (6926623, 366500778) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 166 53 53 24 219 17 27 cML_h1 rIL_h1 750 40 32 6926623 366500778 = (6926623, 366500778) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 166 53 53 24 219 17 27 cML_h1 rIL_h1 750 32 0 6926623 366500778 = (6926623, 366500778) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 166 53 53 24 219 17 = (6926623, 366500778) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 53 + 219 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win5.lo win5.hi 2 (win5.h1) = true := by
  change rowCheck 1431 1600 2 ⟨122, 166, 53, 53, 24, 17, 161⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win5_ok : windowCheck win5 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
