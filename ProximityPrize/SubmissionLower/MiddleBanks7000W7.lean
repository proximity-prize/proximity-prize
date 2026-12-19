import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win7.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=26311
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591, 593]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576]
private theorem hMF_o0 : cFastB 47 47 21 194 47 47 = 594 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 594 = 24 := by decide +kernel
private theorem hML_o0 : buildCMid 47 47 21 194 (nmin (147 + 1) 47) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 594 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 147 47 47 21 = (73953, 6274521, 2233968) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 108 47 47 21 80 68 0 = 635134 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 108 47 47 21 68 0 635134 = 2323843 := by decide +kernel
private theorem hTR_o0 : triRankFastB 108 147 47 47 21 = 2323843 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 201 0 0 = (770301, 3099717) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 161 770301 3099717 = (3353636, 36429657) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 121 3353636 36429657 = (5217920, 118765777) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 81 5217920 118765777 = (6133624, 193988405) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 41 6133624 193988405 = (6273670, 210007311) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 1 6273670 210007311 = (6273670, 210007311) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 1 0 6273670 210007311 = (6273670, 210007311) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 147 47 47 21 194 0 = (6273670, 210007311) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 47 + 194 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  exact hPK_o0_6
private theorem row_o0_ok : rowCheck win7.lo win7.hi 1 (win7.ones 0) = true := by
  change rowCheck 2191 2400 1 ⟨108, 147, 47, 47, 21, 0, 26311⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win7.o1: S=119, D=162, w=51, t=51, u=23, g=1, A=60035
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673]
private theorem hMF_o1 : cFastB 51 51 23 213 51 51 = 696 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 696 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 51 51 23 213 (nmin (162 + 1) 51) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 696 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 162 51 51 23 = (95700, 8930840, 3142580) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 119 51 51 23 80 83 0 = 665666 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 119 51 51 23 80 3 665666 = 3317836 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 119 51 51 23 3 0 3317836 = 3319011 := by decide +kernel
private theorem hTR_o1 : triRankFastB 119 162 51 51 23 = 3319011 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 162 51 51 23 213 1 26 cML_o1 rIL_o1 696 40 224 0 0 = (853601, 4284264) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 162 51 51 23 213 1 26 cML_o1 rIL_o1 696 40 184 853601 4284264 = (4139355, 46840838) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 162 51 51 23 213 1 26 cML_o1 rIL_o1 696 40 144 4139355 46840838 = (6736118, 157660258) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 162 51 51 23 213 1 26 cML_o1 rIL_o1 696 40 104 6736118 157660258 = (8222798, 278512098) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 162 51 51 23 213 1 26 cML_o1 rIL_o1 696 40 64 8222798 278512098 = (8658217, 329282331) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 162 51 51 23 213 1 26 cML_o1 rIL_o1 696 40 24 8658217 329282331 = (8663572, 330077822) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 162 51 51 23 213 1 26 cML_o1 rIL_o1 696 24 0 8663572 330077822 = (8663572, 330077822) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 162 51 51 23 213 1 = (8663572, 330077822) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 51 + 213 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win7.lo win7.hi 1 (win7.ones 1) = true := by
  change rowCheck 2191 2400 1 ⟨119, 162, 51, 51, 23, 1, 60035⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win7.o2: S=129, D=176, w=55, t=55, u=26, g=2, A=677695
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803]
private theorem hMF_o2 : cFastB 55 55 26 231 55 55 = 810 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 55 55 26 231 (nmin (176 + 1) 55) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 810 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 176 55 55 26 = (121095, 12266505, 4304763) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 129 55 55 26 80 97 0 = 696324 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 129 55 55 26 80 17 696324 = 4428651 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 129 55 55 26 17 0 4428651 = 4542024 := by decide +kernel
private theorem hTR_o2 : triRankFastB 129 176 55 55 26 = 4542024 := by
  apply triRankFastB_of_chunk
  rw [show 176 + 1 = 80 + 97 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 97 = 80 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 176 55 55 26 231 2 28 cML_o2 rIL_o2 810 40 246 0 0 = (930951, 5599872) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 176 55 55 26 231 2 28 cML_o2 rIL_o2 810 40 206 930951 5599872 = (4963470, 58141037) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 176 55 55 26 231 2 28 cML_o2 rIL_o2 810 40 166 4963470 58141037 = (8438703, 200414450) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 176 55 55 26 231 2 28 cML_o2 rIL_o2 810 40 126 8438703 200414450 = (10627143, 374875150) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 176 55 55 26 231 2 28 cML_o2 rIL_o2 810 40 86 10627143 374875150 = (11535494, 481042059) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 176 55 55 26 231 2 28 cML_o2 rIL_o2 810 40 46 11535494 481042059 = (11611765, 492365989) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 176 55 55 26 231 2 28 cML_o2 rIL_o2 810 40 6 11611765 492365989 = (11611765, 492365989) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 176 55 55 26 231 2 28 cML_o2 rIL_o2 810 6 0 11611765 492365989 = (11611765, 492365989) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 176 55 55 26 231 2 = (11611765, 492365989) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 55 + 231 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win7.lo win7.hi 1 (win7.ones 2) = true := by
  change rowCheck 2191 2400 1 ⟨129, 176, 55, 55, 26, 2, 677695⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win7.o3: S=139, D=189, w=60, t=60, u=27, g=3, A=16278
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943]
private theorem hMF_o3 : cFastB 60 60 27 249 60 60 = 952 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_o3 : buildCMid 60 60 27 249 (nmin (189 + 1) 60) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 952 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 189 60 60 27 = (152320, 16602166, 5887532) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 139 60 60 27 80 110 0 = 779068 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 139 60 60 27 80 30 779068 = 5583340 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 139 60 60 27 30 0 5583340 = 6164459 := by decide +kernel
private theorem hTR_o3 : triRankFastB 139 189 60 60 27 = 6164459 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 189 60 60 27 249 3 30 cML_o3 rIL_o3 952 40 269 0 0 = (1002351, 7028691) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 189 60 60 27 249 3 30 cML_o3 rIL_o3 952 40 229 1002351 7028691 = (5833600, 70200621) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 189 60 60 27 249 3 30 cML_o3 rIL_o3 952 40 189 5833600 70200621 = (10424164, 246511634) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 189 60 60 27 249 3 30 cML_o3 rIL_o3 952 40 149 10424164 246511634 = (13516644, 484453274) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 189 60 60 27 249 3 30 cML_o3 rIL_o3 952 40 109 13516644 484453274 = (15087830, 665417392) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 189 60 60 27 249 3 30 cML_o3 rIL_o3 952 40 69 15087830 665417392 = (15392720, 710861538) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 189 60 60 27 249 3 30 cML_o3 rIL_o3 952 40 29 15392720 710861538 = (15392729, 710863226) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 189 60 60 27 249 3 30 cML_o3 rIL_o3 952 29 0 15392729 710863226 = (15392729, 710863226) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 189 60 60 27 249 3 = (15392729, 710863226) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 60 + 249 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win7.lo win7.hi 1 (win7.ones 3) = true := by
  change rowCheck 2191 2400 1 ⟨139, 189, 60, 60, 27, 3, 16278⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win7.o4: S=170, D=232, w=79, t=78, u=37, g=4, A=1357
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 968, 1004, 1039, 1073, 1106, 1138, 1169, 1199, 1228, 1256, 1283, 1309, 1334, 1358, 1381, 1403, 1424, 1444, 1463, 1481, 1498, 1514, 1529, 1543, 1556, 1568, 1579, 1589, 1598, 1606, 1613, 1619, 1624, 1628, 1631]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610]
private theorem hMF_o4 : cFastB 79 78 37 311 78 79 = 1633 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1633 = 40 := by decide +kernel
private theorem hML_o4 : buildCMid 79 78 37 311 (nmin (232 + 1) 78) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1633 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 232 79 78 37 = (316025, 42673290, 16109695) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 170 79 78 37 80 153 0 = 1141562 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 170 79 78 37 80 73 1141562 = 8869288 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 170 79 78 37 73 0 8869288 = 15352643 := by decide +kernel
private theorem hTR_o4 : triRankFastB 170 232 79 78 37 = 15352643 := by
  apply triRankFastB_of_chunk
  rw [show 232 + 1 = 80 + 153 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 153 = 80 + 73 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 232 79 78 37 311 4 40 cML_o4 rIL_o4 1633 40 350 0 0 = (1252251, 10023480) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 232 79 78 37 311 4 40 cML_o4 rIL_o4 1633 40 310 1252251 10023480 = (8662716, 99081016) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 232 79 78 37 311 4 40 cML_o4 rIL_o4 1633 40 270 8662716 99081016 = (19628391, 378511597) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 232 79 78 37 311 4 40 cML_o4 rIL_o4 1633 40 230 19628391 378511597 = (28382808, 889354511) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 232 79 78 37 311 4 40 cML_o4 rIL_o4 1633 40 190 28382808 889354511 = (34538668, 1489803191) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 232 79 78 37 311 4 40 cML_o4 rIL_o4 1633 40 150 34538668 1489803191 = (38082898, 1972754665) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 232 79 78 37 311 4 40 cML_o4 rIL_o4 1633 40 110 38082898 1972754665 = (39257088, 2175683603) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 232 79 78 37 311 4 40 cML_o4 rIL_o4 1633 40 70 39257088 2175683603 = (39312433, 2187111815) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 232 79 78 37 311 4 40 cML_o4 rIL_o4 1633 40 30 39312433 2187111815 = (39312433, 2187111815) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 232 79 78 37 311 4 40 cML_o4 rIL_o4 1633 30 0 39312433 2187111815 = (39312433, 2187111815) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 232 79 78 37 311 4 = (39312433, 2187111815) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 79 + 311 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win7.lo win7.hi 1 (win7.ones 4) = true := by
  change rowCheck 2191 2400 1 ⟨170, 232, 79, 78, 37, 4, 1357⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win7.o5: S=186, D=253, w=85, t=84, u=36, g=5, A=1230
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 962, 999, 1036, 1073, 1110, 1147, 1184, 1220, 1255, 1289, 1322, 1354, 1385, 1415, 1444, 1472, 1499, 1525, 1550, 1574, 1597, 1619, 1640, 1660, 1679, 1697, 1714, 1730, 1745, 1759, 1772, 1784, 1795, 1805, 1814, 1822, 1829, 1835, 1840, 1844, 1847]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761, 1804, 1847]
private theorem hMF_o5 : cFastB 85 84 36 338 84 85 = 1849 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1849 = 43 := by decide +kernel
private theorem hML_o5 : buildCMid 85 84 36 338 (nmin (253 + 1) 84) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1849 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 253 85 84 36 = (391106, 57484239, 21277396) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 186 85 84 36 80 174 0 = 1192051 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 186 85 84 36 80 94 1192051 = 9364273 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 186 85 84 36 80 14 9364273 = 20829050 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 186 85 84 36 14 0 20829050 = 20927750 := by decide +kernel
private theorem hTR_o5 : triRankFastB 186 253 85 84 36 = 20927750 := by
  apply triRankFastB_of_chunk
  rw [show 253 + 1 = 80 + 174 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 174 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 253 85 84 36 338 5 43 cML_o5 rIL_o5 1849 40 383 0 0 = (1371251, 12343511) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 253 85 84 36 338 5 43 cML_o5 rIL_o5 1849 40 343 1371251 12343511 = (9560075, 118837905) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 253 85 84 36 338 5 43 cML_o5 rIL_o5 1849 40 303 9560075 118837905 = (23322360, 452729646) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 253 85 84 36 338 5 43 cML_o5 rIL_o5 1849 40 263 23322360 452729646 = (34833954, 1086073912) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 253 85 84 36 338 5 43 cML_o5 rIL_o5 1849 40 223 34833954 1086073912 = (43429614, 1893563332) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 253 85 84 36 338 5 43 cML_o5 rIL_o5 1849 40 183 43429614 1893563332 = (49066874, 2644599952) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 253 85 84 36 338 5 43 cML_o5 rIL_o5 1849 40 143 49066874 2644599952 = (51790795, 3111180929) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 253 85 84 36 338 5 43 cML_o5 rIL_o5 1849 40 103 51790795 3111180929 = (52331425, 3222946580) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 253 85 84 36 338 5 43 cML_o5 rIL_o5 1849 40 63 52331425 3222946580 = (52331874, 3223057091) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 253 85 84 36 338 5 43 cML_o5 rIL_o5 1849 40 23 52331874 3223057091 = (52331874, 3223057091) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 253 85 84 36 338 5 43 cML_o5 rIL_o5 1849 23 0 52331874 3223057091 = (52331874, 3223057091) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 253 85 84 36 338 5 = (52331874, 3223057091) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 85 + 338 = 40 + 383 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 383 = 40 + 343 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 343 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win7.lo win7.hi 1 (win7.ones 5) = true := by
  change rowCheck 2191 2400 1 ⟨186, 253, 85, 84, 36, 5, 1230⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win7.o6: S=189, D=260, w=80, t=79, u=37, g=6, A=1945
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1006, 1042, 1077, 1111, 1144, 1176, 1207, 1237, 1266, 1294, 1321, 1347, 1372, 1396, 1419, 1441, 1462, 1482, 1501, 1519, 1536, 1552, 1567, 1581, 1594, 1606, 1617, 1627, 1636, 1644, 1651, 1657, 1662, 1666, 1669]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659]
private theorem hMF_o6 : cFastB 80 79 37 340 79 80 = 1671 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1671 = 40 := by decide +kernel
private theorem hML_o6 : buildCMid 80 79 37 340 (nmin (260 + 1) 79) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1671 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 260 80 79 37 = (369331, 55160696, 19111585) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 189 80 79 37 80 181 0 = 841187 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 189 80 79 37 80 101 841187 = 7711654 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 189 80 79 37 80 21 7711654 = 19773803 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 189 80 79 37 21 0 19773803 = 20081957 := by decide +kernel
private theorem hTR_o6 : triRankFastB 189 260 80 79 37 = 20081957 := by
  apply triRankFastB_of_chunk
  rw [show 260 + 1 = 80 + 181 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 181 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 260 80 79 37 340 6 40 cML_o6 rIL_o6 1671 40 380 0 0 = (1406951, 14070796) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 260 80 79 37 340 6 40 cML_o6 rIL_o6 1671 40 340 1406951 14070796 = (9835106, 132006026) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 260 80 79 37 340 6 40 cML_o6 rIL_o6 1671 40 300 9835106 132006026 = (22727261, 492697189) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 260 80 79 37 340 6 40 cML_o6 rIL_o6 1671 40 260 22727261 492697189 = (33292581, 1148055415) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 260 80 79 37 340 6 40 cML_o6 rIL_o6 1671 40 220 33292581 1148055415 = (41193961, 1950139655) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 260 80 79 37 340 6 40 cML_o6 rIL_o6 1671 40 180 41193961 1950139655 = (46421741, 2686460695) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 260 80 79 37 340 6 40 cML_o6 rIL_o6 1671 40 140 46421741 2686460695 = (48998497, 3147657926) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 260 80 79 37 340 6 40 cML_o6 rIL_o6 1671 40 100 48998497 3147657926 = (49520567, 3259473197) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 260 80 79 37 340 6 40 cML_o6 rIL_o6 1671 40 60 49520567 3259473197 = (49521096, 3259606963) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 260 80 79 37 340 6 40 cML_o6 rIL_o6 1671 40 20 49521096 3259606963 = (49521096, 3259606963) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 260 80 79 37 340 6 40 cML_o6 rIL_o6 1671 20 0 49521096 3259606963 = (49521096, 3259606963) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 260 80 79 37 340 6 = (49521096, 3259606963) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 80 + 340 = 40 + 380 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 380 = 40 + 340 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 340 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win7.lo win7.hi 1 (win7.ones 6) = true := by
  change rowCheck 2191 2400 1 ⟨189, 260, 80, 79, 37, 6, 1945⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win7.o7: S=172, D=234, w=75, t=75, u=34, g=7, A=469519
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 909, 942, 974, 1005, 1035, 1064, 1092, 1119, 1145, 1170, 1194, 1217, 1239, 1260, 1280, 1299, 1317, 1334, 1350, 1365, 1379, 1392, 1404, 1415, 1425, 1434, 1442, 1449, 1455, 1460, 1464, 1467, 1469]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437]
private theorem hMF_o7 : cFastB 75 75 34 309 75 75 = 1470 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1470 = 38 := by decide +kernel
private theorem hML_o7 : buildCMid 75 75 34 309 (nmin (234 + 1) 75) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1470 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 234 75 75 34 = (290325, 39228665, 14046655) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 172 75 75 34 80 155 0 = 961062 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 172 75 75 34 80 75 961062 = 7893060 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 172 75 75 34 75 0 7893060 = 14484295 := by decide +kernel
private theorem hTR_o7 : triRankFastB 172 234 75 75 34 = 14484295 := by
  apply triRankFastB_of_chunk
  rw [show 234 + 1 = 80 + 155 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 155 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 234 75 75 34 309 7 38 cML_o7 rIL_o7 1470 40 344 0 0 = (1246301, 13714944) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 234 75 75 34 309 7 38 cML_o7 rIL_o7 1470 40 304 1246301 13714944 = (8534456, 124364917) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 234 75 75 34 309 7 38 cML_o7 rIL_o7 1470 40 264 8534456 124364917 = (18180773, 443197692) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 234 75 75 34 309 7 38 cML_o7 rIL_o7 1470 40 224 18180773 443197692 = (25639260, 961852153) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 234 75 75 34 309 7 38 cML_o7 rIL_o7 1470 40 184 25639260 961852153 = (30746420, 1518563813) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 234 75 75 34 309 7 38 cML_o7 rIL_o7 1470 40 144 30746420 1518563813 = (33503330, 1925545483) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 234 75 75 34 309 7 38 cML_o7 rIL_o7 1470 40 104 33503330 1925545483 = (34219530, 2056998192) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 234 75 75 34 309 7 38 cML_o7 rIL_o7 1470 40 64 34219530 2056998192 = (34227580, 2058758729) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 234 75 75 34 309 7 38 cML_o7 rIL_o7 1470 40 24 34227580 2058758729 = (34227580, 2058758729) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 234 75 75 34 309 7 38 cML_o7 rIL_o7 1470 24 0 34227580 2058758729 = (34227580, 2058758729) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 234 75 75 34 309 7 = (34227580, 2058758729) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 75 + 309 = 40 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 344 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win7.lo win7.hi 1 (win7.ones 7) = true := by
  change rowCheck 2191 2400 1 ⟨172, 234, 75, 75, 34, 7, 469519⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win7.o8: S=181, D=246, w=79, t=79, u=35, g=8, A=196122
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1025, 1059, 1092, 1124, 1155, 1185, 1214, 1242, 1269, 1295, 1320, 1344, 1367, 1389, 1410, 1430, 1449, 1467, 1484, 1500, 1515, 1529, 1542, 1554, 1565, 1575, 1584, 1592, 1599, 1605, 1610, 1614, 1617, 1619]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614]
private theorem hMF_o8 : cFastB 79 79 35 325 79 79 = 1620 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1620 = 40 := by decide +kernel
private theorem hML_o8 : buildCMid 79 79 35 325 (nmin (246 + 1) 79) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1620 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 246 79 79 35 = (336150, 47761380, 17100210) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 181 79 79 35 80 167 0 = 1013064 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 181 79 79 35 80 87 1013064 = 8338440 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 181 79 79 35 80 7 8338440 = 17646984 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 181 79 79 35 7 0 17646984 = 17661810 := by decide +kernel
private theorem hTR_o8 : triRankFastB 181 246 79 79 35 = 17661810 := by
  apply triRankFastB_of_chunk
  rw [show 246 + 1 = 80 + 167 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 167 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 364 0 0 = (1311751, 15744874) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 324 1311751 15744874 = (9101801, 140633153) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 284 9101801 140633153 = (20472286, 501993803) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 244 20472286 501993803 = (29488471, 1109541869) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 204 29488471 1109541869 = (35915471, 1796739069) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 164 35915471 1796739069 = (39750472, 2356576437) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 124 39750472 2356576437 = (41135592, 2610291881) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 84 41135592 2610291881 = (41225906, 2629890416) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 44 41225906 2629890416 = (41225906, 2629890416) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 4 41225906 2629890416 = (41225906, 2629890416) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 4 0 41225906 2629890416 = (41225906, 2629890416) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 246 79 79 35 325 8 = (41225906, 2629890416) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 79 + 325 = 40 + 364 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 364 = 40 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 324 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win7.lo win7.hi 1 (win7.ones 8) = true := by
  change rowCheck 2191 2400 1 ⟨181, 246, 79, 79, 35, 8, 196122⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win7.o9: S=141, D=192, w=61, t=61, u=28, g=1, A=795
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 608, 635, 661, 686, 710, 733, 755, 776, 796, 815, 833, 850, 866, 881, 895, 908, 920, 931, 941, 950, 958, 965, 971, 976, 980, 983, 985]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958]
private theorem hMF_o9 : cFastB 61 61 28 253 61 61 = 986 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 986 = 31 := by decide +kernel
private theorem hML_o9 : buildCMid 61 61 28 253 (nmin (192 + 1) 61) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 986 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 192 61 61 28 = (160225, 17743070, 6306340) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 141 61 61 28 80 113 0 = 787539 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 141 61 61 28 80 33 787539 = 5799305 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 141 61 61 28 33 0 5799305 = 6562875 := by decide +kernel
private theorem hTR_o9 : triRankFastB 141 192 61 61 28 = 6562875 := by
  apply triRankFastB_of_chunk
  rw [show 192 + 1 = 80 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 113 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 192 61 61 28 253 1 31 cML_o9 rIL_o9 986 40 274 0 0 = (1032101, 5171934) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 192 61 61 28 253 1 31 cML_o9 rIL_o9 986 40 234 1032101 5171934 = (6137371, 58806180) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 192 61 61 28 253 1 31 cML_o9 rIL_o9 986 40 194 6137371 58806180 = (11212988, 225926484) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 192 61 61 28 253 1 31 cML_o9 rIL_o9 986 40 154 11212988 225926484 = (14764868, 477003624) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 192 61 61 28 253 1 31 cML_o9 rIL_o9 986 40 114 14764868 477003624 = (16739432, 692804652) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 192 61 61 28 253 1 31 cML_o9 rIL_o9 986 40 74 16739432 692804652 = (17284252, 771571089) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 192 61 61 28 253 1 31 cML_o9 rIL_o9 986 40 34 17284252 771571089 = (17290707, 772718386) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 192 61 61 28 253 1 31 cML_o9 rIL_o9 986 34 0 17290707 772718386 = (17290707, 772718386) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 192 61 61 28 253 1 = (17290707, 772718386) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 61 + 253 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win7.lo win7.hi 1 (win7.ones 9) = true := by
  change rowCheck 2191 2400 1 ⟨141, 192, 61, 61, 28, 1, 795⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win7.h0: S=46, D=63, w=19, t=19, u=9, g=1, A=80
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 74, 82, 89, 95, 100, 104, 107, 109]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem hMF_h0 : cFastB 19 19 9 82 19 19 = 110 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 110 = 10 := by decide +kernel
private theorem hML_h0 : buildCMid 19 19 9 82 (nmin (63 + 1) 19) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 110 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 63 19 19 9 = (5995, 216315, 72930) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 46 19 19 9 64 0 0 = 81289 := by decide +kernel
private theorem hTR_h0 : triRankFastB 46 63 19 19 9 = 81289 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 63 19 19 9 82 1 10 cML_h0 rIL_h0 110 40 61 0 0 = (138483, 1191734) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 63 19 19 9 82 1 10 cML_h0 rIL_h0 110 40 21 138483 1191734 = (201464, 3236577) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 63 19 19 9 82 1 10 cML_h0 rIL_h0 110 21 0 201464 3236577 = (201464, 3236577) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 63 19 19 9 82 1 = (201464, 3236577) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 19 + 82 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win7.lo win7.hi 2 (win7.h0) = true := by
  change rowCheck 2191 2400 2 ⟨46, 63, 19, 19, 9, 1, 80⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win7.h1: S=119, D=162, w=52, t=52, u=25, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 428, 452, 475, 497, 518, 538, 557, 575, 592, 608, 623, 637, 650, 662, 673, 683, 692, 700, 707, 713, 718, 722, 725, 727]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696]
private theorem hMF_h1 : cFastB 52 52 25 214 52 52 = 728 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 728 = 26 := by decide +kernel
private theorem hML_h1 : buildCMid 52 52 25 214 (nmin (162 + 1) 52) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 728 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 162 52 52 25 = (99736, 9330958, 3350659) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 119 52 52 25 80 83 0 = 704193 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 119 52 52 25 80 3 704193 = 3445759 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 119 52 52 25 3 0 3445759 = 3446934 := by decide +kernel
private theorem hTR_h1 : triRankFastB 119 162 52 52 25 = 3446934 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 162 52 52 25 214 15 26 cML_h1 rIL_h1 728 40 226 0 0 = (770301, 14654232) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 162 52 52 25 214 15 26 cML_h1 rIL_h1 728 40 186 770301 14654232 = (3675516, 102730430) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 162 52 52 25 214 15 26 cML_h1 rIL_h1 728 40 146 3675516 102730430 = (5683676, 236207150) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 162 52 52 25 214 15 26 cML_h1 rIL_h1 728 40 106 5683676 236207150 = (6528821, 324379740) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 162 52 52 25 214 15 26 cML_h1 rIL_h1 728 40 66 6528821 324379740 = (6582192, 331684818) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 162 52 52 25 214 15 26 cML_h1 rIL_h1 728 40 26 6582192 331684818 = (6582192, 331684818) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 162 52 52 25 214 15 26 cML_h1 rIL_h1 728 26 0 6582192 331684818 = (6582192, 331684818) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 162 52 52 25 214 15 = (6582192, 331684818) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 52 + 214 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win7.lo win7.hi 2 (win7.h1) = true := by
  change rowCheck 2191 2400 2 ⟨119, 162, 52, 52, 25, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win7_ok : windowCheck win7 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
