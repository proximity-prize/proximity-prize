import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win7.o0: S=106, D=144, w=46, t=46, u=21, g=0, A=49724
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 362, 382, 401, 419, 436, 452, 467, 481, 494, 506, 517, 527, 536, 544, 551, 557, 562, 566, 569, 571]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552]
private theorem hMF_o0 : cFastB 46 46 21 190 46 46 = 572 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 572 = 23 := by decide +kernel
private theorem hML_o0 : buildCMid 46 46 21 190 (nmin (144 + 1) 46) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 572 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 144 46 46 21 = (69784, 5799365, 2066504) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 106 46 46 21 80 65 0 = 629327 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 106 46 46 21 65 0 629327 = 2158447 := by decide +kernel
private theorem hTR_o0 : triRankFastB 106 144 46 46 21 = 2158447 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 196 0 0 = (752451, 3028800) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 156 752451 3028800 = (3187690, 35340502) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 116 3187690 35340502 = (4900789, 112700228) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 76 4900789 112700228 = (5700985, 179031578) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 36 5700985 179031578 = (5799005, 190250111) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 36 0 5799005 190250111 = (5799005, 190250111) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 144 46 46 21 190 0 = (5799005, 190250111) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 46 + 190 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win7.lo win7.hi 1 (win7.ones 0) = true := by
  change rowCheck 2191 2400 1 ⟨106, 144, 46, 46, 21, 0, 49724⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win7.o1: S=118, D=161, w=50, t=50, u=23, g=1, A=46946
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647]
private theorem hMF_o1 : cFastB 50 50 23 211 50 50 = 672 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem hML_o1 : buildCMid 50 50 23 211 (nmin (161 + 1) 50) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 672 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 161 50 50 23 = (92064, 8523928, 2969188) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 118 50 50 23 80 82 0 = 635602 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 118 50 50 23 80 2 635602 = 3163697 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 118 50 50 23 2 0 3163697 = 3164166 := by decide +kernel
private theorem hTR_o1 : triRankFastB 118 161 50 50 23 = 3164166 := by
  apply triRankFastB_of_chunk
  rw [show 161 + 1 = 80 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 82 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 161 50 50 23 211 1 25 cML_o1 rIL_o1 672 40 221 0 0 = (847651, 4254675) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 161 50 50 23 211 1 25 cML_o1 rIL_o1 672 40 181 847651 4254675 = (4021901, 46372375) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 161 50 50 23 211 1 25 cML_o1 rIL_o1 672 40 141 4021901 46372375 = (6486932, 154105779) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 161 50 50 23 211 1 25 cML_o1 rIL_o1 672 40 101 6486932 154105779 = (7879092, 268705459) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 161 50 50 23 211 1 25 cML_o1 rIL_o1 672 40 61 7879092 268705459 = (8264662, 313936434) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 161 50 50 23 211 1 25 cML_o1 rIL_o1 672 40 21 8264662 313936434 = (8267616, 314378354) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 161 50 50 23 211 1 25 cML_o1 rIL_o1 672 21 0 8267616 314378354 = (8267616, 314378354) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 161 50 50 23 211 1 = (8267616, 314378354) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 50 + 211 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win7.lo win7.hi 1 (win7.ones 1) = true := by
  change rowCheck 2191 2400 1 ⟨118, 161, 50, 50, 23, 1, 46946⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win7.o2: S=127, D=172, w=55, t=55, u=25, g=2, A=30524
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803]
private theorem hMF_o2 : cFastB 55 55 25 227 55 55 = 806 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 55 55 25 227 (nmin (172 + 1) 55) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 806 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 172 55 55 25 = (117273, 11643073, 4155515) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 127 55 55 25 80 93 0 = 748110 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 127 55 55 25 80 13 748110 = 4303172 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 127 55 55 25 13 0 4303172 = 4356862 := by decide +kernel
private theorem hTR_o2 : triRankFastB 127 172 55 55 25 = 4356862 := by
  apply triRankFastB_of_chunk
  rw [show 172 + 1 = 80 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 93 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 172 55 55 25 227 2 28 cML_o2 rIL_o2 806 40 242 0 0 = (907151, 5457716) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 172 55 55 25 227 2 28 cML_o2 rIL_o2 806 40 202 907151 5457716 = (4807015, 56443600) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 172 55 55 25 227 2 28 cML_o2 rIL_o2 806 40 162 4807015 56443600 = (8133135, 192774982) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 172 55 55 25 227 2 28 cML_o2 rIL_o2 806 40 122 8133135 192774982 = (10178775, 355775002) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 172 55 55 25 227 2 28 cML_o2 rIL_o2 806 40 82 10178775 355775002 = (10961689, 446937314) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 172 55 55 25 227 2 28 cML_o2 rIL_o2 806 40 42 10961689 446937314 = (11008021, 453788943) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 172 55 55 25 227 2 28 cML_o2 rIL_o2 806 40 2 11008021 453788943 = (11008021, 453788943) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 172 55 55 25 227 2 28 cML_o2 rIL_o2 806 2 0 11008021 453788943 = (11008021, 453788943) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 172 55 55 25 227 2 = (11008021, 453788943) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 55 + 227 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win7.lo win7.hi 1 (win7.ones 2) = true := by
  change rowCheck 2191 2400 1 ⟨127, 172, 55, 55, 25, 2, 30524⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win7.o3: S=139, D=189, w=60, t=60, u=27, g=3, A=5389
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
  change rowCheck 2191 2400 1 ⟨139, 189, 60, 60, 27, 3, 5389⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win7.o4: S=170, D=232, w=79, t=78, u=37, g=4, A=1192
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
  change rowCheck 2191 2400 1 ⟨170, 232, 79, 78, 37, 4, 1192⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win7.o5: S=186, D=253, w=85, t=84, u=36, g=5, A=1102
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
  change rowCheck 2191 2400 1 ⟨186, 253, 85, 84, 36, 5, 1102⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win7.o6: S=189, D=260, w=80, t=79, u=37, g=6, A=1657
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
  change rowCheck 2191 2400 1 ⟨189, 260, 80, 79, 37, 6, 1657⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win7.o7: S=170, D=231, w=74, t=74, u=34, g=7, A=30163
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 874, 907, 939, 970, 1000, 1029, 1057, 1084, 1110, 1135, 1159, 1182, 1204, 1225, 1245, 1264, 1282, 1299, 1315, 1330, 1344, 1357, 1369, 1380, 1390, 1399, 1407, 1414, 1420, 1425, 1429, 1432, 1434]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398]
private theorem hMF_o7 : cFastB 74 74 34 305 74 74 = 1435 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1435 = 37 := by decide +kernel
private theorem hML_o7 : buildCMid 74 74 34 305 (nmin (231 + 1) 74) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1435 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 231 74 74 34 = (279825, 37322915, 13370980) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 170 74 74 34 80 152 0 = 958274 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 170 74 74 34 80 72 958274 = 7822529 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 170 74 74 34 72 0 7822529 = 13822655 := by decide +kernel
private theorem hTR_o7 : triRankFastB 170 231 74 74 34 = 13822655 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 80 + 152 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 152 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 231 74 74 34 305 7 37 cML_o7 rIL_o7 1435 40 339 0 0 = (1228451, 13519077) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 231 74 74 34 305 7 37 cML_o7 rIL_o7 1435 40 299 1228451 13519077 = (8370131, 122403435) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 231 74 74 34 305 7 37 cML_o7 rIL_o7 1435 40 259 8370131 122403435 = (17599416, 434074897) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 231 74 74 34 305 7 37 cML_o7 rIL_o7 1435 40 219 17599416 434074897 = (24675430, 933465951) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 231 74 74 34 305 7 37 cML_o7 rIL_o7 1435 40 179 24675430 933465951 = (29455770, 1459368751) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 231 74 74 34 305 7 37 cML_o7 rIL_o7 1435 40 139 29455770 1459368751 = (31943996, 1828800847) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 231 74 74 34 305 7 37 cML_o7 rIL_o7 1435 40 99 31943996 1828800847 = (32512806, 1933406311) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 231 74 74 34 305 7 37 cML_o7 rIL_o7 1435 40 59 32512806 1933406311 = (32514902, 1933868305) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 231 74 74 34 305 7 37 cML_o7 rIL_o7 1435 40 19 32514902 1933868305 = (32514902, 1933868305) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 231 74 74 34 305 7 37 cML_o7 rIL_o7 1435 19 0 32514902 1933868305 = (32514902, 1933868305) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 231 74 74 34 305 7 = (32514902, 1933868305) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 74 + 305 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win7.lo win7.hi 1 (win7.ones 7) = true := by
  change rowCheck 2191 2400 1 ⟨170, 231, 74, 74, 34, 7, 30163⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win7.o8: S=178, D=242, w=78, t=78, u=35, g=8, A=35266
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 989, 1023, 1056, 1088, 1119, 1149, 1178, 1206, 1233, 1259, 1284, 1308, 1331, 1353, 1374, 1394, 1413, 1431, 1448, 1464, 1479, 1493, 1506, 1518, 1529, 1539, 1548, 1556, 1563, 1569, 1574, 1578, 1581, 1583]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573]
private theorem hMF_o8 : cFastB 78 78 35 320 78 78 = 1584 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1584 = 39 := by decide +kernel
private theorem hML_o8 : buildCMid 78 78 35 320 (nmin (242 + 1) 78) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1584 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 242 78 78 35 = (323136, 45187428, 16245744) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 178 78 78 35 80 163 0 = 1010936 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 178 78 78 35 80 83 1010936 = 8277000 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 178 78 78 35 80 3 8277000 = 16677695 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 178 78 78 35 3 0 16677695 = 16679460 := by decide +kernel
private theorem hTR_o8 : triRankFastB 178 242 78 78 35 = 16679460 := by
  apply triRankFastB_of_chunk
  rw [show 242 + 1 = 80 + 163 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 163 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 242 78 78 35 320 8 39 cML_o8 rIL_o8 1584 40 358 0 0 = (1287951, 15459918) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 242 78 78 35 320 8 39 cML_o8 rIL_o8 1584 40 318 1287951 15459918 = (8915147, 137867492) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 242 78 78 35 320 8 39 cML_o8 rIL_o8 1584 40 278 8915147 137867492 = (19766995, 489834030) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 242 78 78 35 320 8 39 cML_o8 rIL_o8 1584 40 238 19766995 489834030 = (28295042, 1073047809) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 242 78 78 35 320 8 39 cML_o8 rIL_o8 1584 40 198 28295042 1073047809 = (34290522, 1720038369) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 242 78 78 35 320 8 39 cML_o8 rIL_o8 1584 40 158 34290522 1720038369 = (37751683, 2228287397) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 242 78 78 35 320 8 39 cML_o8 rIL_o8 1584 40 118 37751683 2228287397 = (38875872, 2434764722) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 242 78 78 35 320 8 39 cML_o8 rIL_o8 1584 40 78 38875872 2434764722 = (38922017, 2444808964) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 242 78 78 35 320 8 39 cML_o8 rIL_o8 1584 40 38 38922017 2444808964 = (38922017, 2444808964) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 242 78 78 35 320 8 39 cML_o8 rIL_o8 1584 38 0 38922017 2444808964 = (38922017, 2444808964) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 242 78 78 35 320 8 = (38922017, 2444808964) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 78 + 320 = 40 + 358 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 358 = 40 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 318 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win7.lo win7.hi 1 (win7.ones 8) = true := by
  change rowCheck 2191 2400 1 ⟨178, 242, 78, 78, 35, 8, 35266⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win7.o9: S=138, D=188, w=60, t=60, u=27, g=1, A=790
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927]
private theorem hMF_o9 : cFastB 60 60 27 248 60 60 = 952 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_o9 : buildCMid 60 60 27 248 (nmin (188 + 1) 60) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 952 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 188 60 60 27 = (151368, 16422238, 5849774) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 138 60 60 27 80 109 0 = 779068 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 138 60 60 27 80 29 779068 = 5534886 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 138 60 60 27 29 0 5534886 = 6060691 := by decide +kernel
private theorem hTR_o9 : triRankFastB 138 188 60 60 27 = 6060691 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 188 60 60 27 248 1 30 cML_o9 rIL_o9 952 40 268 0 0 = (1008301, 5053578) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 188 60 60 27 248 1 30 cML_o9 rIL_o9 952 40 228 1008301 5053578 = (5885377, 57252298) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 188 60 60 27 248 1 30 cML_o9 rIL_o9 952 40 188 5885377 57252298 = (10614173, 217421002) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 188 60 60 27 248 1 30 cML_o9 rIL_o9 952 40 148 10614173 217421002 = (13863693, 450836722) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 188 60 60 27 248 1 30 cML_o9 rIL_o9 952 40 108 13863693 450836722 = (15591083, 641240419) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 188 60 60 27 248 1 30 cML_o9 rIL_o9 952 40 68 15591083 641240419 = (15993463, 699486248) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 188 60 60 27 248 1 30 cML_o9 rIL_o9 952 40 28 15993463 699486248 = (15994434, 699660664) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 188 60 60 27 248 1 30 cML_o9 rIL_o9 952 28 0 15994434 699660664 = (15994434, 699660664) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 188 60 60 27 248 1 = (15994434, 699660664) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 60 + 248 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win7.lo win7.hi 1 (win7.ones 9) = true := by
  change rowCheck 2191 2400 1 ⟨138, 188, 60, 60, 27, 1, 790⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win7.h0: S=46, D=63, w=19, t=19, u=9, g=1, A=78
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
  change rowCheck 2191 2400 2 ⟨46, 63, 19, 19, 9, 1, 78⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win7.h1: S=116, D=158, w=51, t=51, u=24, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 424, 447, 469, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696]
private theorem hMF_h1 : cFastB 51 51 24 209 51 51 = 700 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem hML_h1 : buildCMid 51 51 24 209 (nmin (158 + 1) 51) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 700 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 158 51 51 24 = (93450, 8533000, 3075200) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 116 51 51 24 80 79 0 = 695611 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 116 51 51 24 79 0 695611 = 3143591 := by decide +kernel
private theorem hTR_h1 : triRankFastB 116 158 51 51 24 = 3143591 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 158 51 51 24 209 15 26 cML_h1 rIL_h1 700 40 220 0 0 = (746501, 14202676) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 158 51 51 24 209 15 26 cML_h1 rIL_h1 700 40 180 746501 14202676 = (3456454, 97780874) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 158 51 51 24 209 15 26 cML_h1 rIL_h1 700 40 140 3456454 97780874 = (5261334, 219347794) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 158 51 51 24 209 15 26 cML_h1 rIL_h1 700 40 100 5261334 219347794 = (5951434, 291614570) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 158 51 51 24 209 15 26 cML_h1 rIL_h1 700 40 60 5951434 291614570 = (5976814, 295101095) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 158 51 51 24 209 15 26 cML_h1 rIL_h1 700 40 20 5976814 295101095 = (5976814, 295101095) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 158 51 51 24 209 15 26 cML_h1 rIL_h1 700 20 0 5976814 295101095 = (5976814, 295101095) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 158 51 51 24 209 15 = (5976814, 295101095) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 51 + 209 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win7.lo win7.hi 2 (win7.h1) = true := by
  change rowCheck 2191 2400 2 ⟨116, 158, 51, 51, 24, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win7_ok : windowCheck win7 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
