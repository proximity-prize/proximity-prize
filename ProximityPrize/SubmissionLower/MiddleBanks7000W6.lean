import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win6.o0: S=100, D=136, w=43, t=43, u=20, g=0, A=98167
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 314, 333, 351, 368, 384, 399, 413, 426, 438, 449, 459, 468, 476, 483, 489, 494, 498, 501, 503]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484]
private theorem hMF_o0 : cFastB 43 43 20 179 43 43 = 504 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 504 = 22 := by decide +kernel
private theorem hML_o0 : buildCMid 43 43 20 179 (nmin (136 + 1) 43) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 504 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 136 43 43 20 = (58212, 4562880, 1613178) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 100 43 43 20 80 57 0 = 582768 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 100 43 43 20 57 0 582768 = 1699968 := by decide +kernel
private theorem hTR_o0 : triRankFastB 100 136 43 43 20 = 1699968 := by
  apply triRankFastB_of_chunk
  rw [show 136 + 1 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 182 0 0 = (704851, 2839688) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 142 704851 2839688 = (2716451, 32273455) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 102 2716451 32273455 = (4025645, 95506565) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 62 4025645 95506565 = (4536571, 138959116) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 22 4536571 138959116 = (4562766, 141981402) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 22 0 4562766 141981402 = (4562766, 141981402) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 136 43 43 20 179 0 = (4562766, 141981402) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 43 + 179 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win6.lo win6.hi 1 (win6.ones 0) = true := by
  change rowCheck 2451 2800 1 ⟨100, 136, 43, 43, 20, 0, 98167⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win6.o1: S=112, D=152, w=48, t=48, u=23, g=1, A=34594
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 371, 393, 414, 434, 453, 471, 488, 504, 519, 533, 546, 558, 569, 579, 588, 596, 603, 609, 614, 618, 621, 623]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622]
private theorem hMF_o1 : cFastB 48 48 23 200 48 48 = 624 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 624 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 48 48 23 200 (nmin (152 + 1) 48) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 624 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 152 48 48 23 = (80496, 7051148, 2495908) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 112 48 48 23 80 73 0 = 648656 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 112 48 48 23 73 0 648656 = 2638179 := by decide +kernel
private theorem hTR_o1 : triRankFastB 112 152 48 48 23 = 2638179 := by
  apply triRankFastB_of_chunk
  rw [show 152 + 1 = 80 + 73 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 152 48 48 23 200 1 24 cML_o1 rIL_o1 624 40 208 0 0 = (794101, 3988374) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 152 48 48 23 200 1 24 cML_o1 rIL_o1 624 40 168 794101 3988374 = (3569939, 42782175) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 152 48 48 23 200 1 24 cML_o1 rIL_o1 624 40 128 3569939 42782175 = (5604359, 135729919) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 152 48 48 23 200 1 24 cML_o1 rIL_o1 624 40 88 5604359 135729919 = (6641563, 222731666) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 152 48 48 23 200 1 24 cML_o1 rIL_o1 624 40 48 6641563 222731666 = (6828200, 244518753) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 152 48 48 23 200 1 24 cML_o1 rIL_o1 624 40 8 6828200 244518753 = (6828200, 244518753) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 152 48 48 23 200 1 24 cML_o1 rIL_o1 624 8 0 6828200 244518753 = (6828200, 244518753) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 152 48 48 23 200 1 = (6828200, 244518753) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 48 + 200 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win6.lo win6.hi 1 (win6.ones 1) = true := by
  change rowCheck 2451 2800 1 ⟨112, 152, 48, 48, 23, 1, 34594⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win6.o2: S=123, D=167, w=53, t=52, u=25, g=2, A=33575
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747]
private theorem hMF_o2 : cFastB 53 52 25 220 52 53 = 753 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 753 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 53 52 25 220 (nmin (167 + 1) 52) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 753 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 167 53 52 25 = (106576, 10262108, 3645774) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 123 53 52 25 80 88 0 = 708726 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 123 53 52 25 80 8 708726 = 3814390 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 123 53 52 25 8 0 3814390 = 3828520 := by decide +kernel
private theorem hTR_o2 : triRankFastB 123 167 53 52 25 = 3828520 := by
  apply triRankFastB_of_chunk
  rw [show 167 + 1 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 167 53 52 25 220 2 27 cML_o2 rIL_o2 753 40 233 0 0 = (877401, 5280021) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 167 53 52 25 220 2 27 cML_o2 rIL_o2 753 40 193 877401 5280021 = (4461017, 54161664) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 167 53 52 25 220 2 27 cML_o2 rIL_o2 753 40 153 4461017 54161664 = (7384275, 179878435) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 167 53 52 25 220 2 27 cML_o2 rIL_o2 753 40 113 7384275 179878435 = (9107295, 320670015) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 167 53 52 25 220 2 27 cML_o2 rIL_o2 753 40 73 9107295 320670015 = (9672928, 387217168) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 167 53 52 25 220 2 27 cML_o2 rIL_o2 753 40 33 9672928 387217168 = (9687984, 389462835) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 167 53 52 25 220 2 27 cML_o2 rIL_o2 753 33 0 9687984 389462835 = (9687984, 389462835) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 167 53 52 25 220 2 = (9687984, 389462835) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 53 + 220 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win6.lo win6.hi 1 (win6.ones 2) = true := by
  change rowCheck 2451 2800 1 ⟨123, 167, 53, 52, 25, 2, 33575⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win6.o3: S=135, D=184, w=58, t=58, u=26, g=3, A=8729
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882]
private theorem hMF_o3 : cFastB 58 58 26 242 58 58 = 891 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem hML_o3 : buildCMid 58 58 26 242 (nmin (184 + 1) 58) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 891 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 184 58 58 26 = (138996, 14735655, 5191938) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 135 58 58 26 80 105 0 = 737274 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 135 58 58 26 80 25 737274 = 5111454 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 135 58 58 26 25 0 5111454 = 5453679 := by decide +kernel
private theorem hTR_o3 : triRankFastB 135 184 58 58 26 = 5453679 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 184 58 58 26 242 3 29 cML_o3 rIL_o3 891 40 260 0 0 = (972601, 6821246) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 184 58 58 26 242 3 29 cML_o3 rIL_o3 891 40 220 972601 6821246 = (5463331, 67702107) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 184 58 58 26 242 3 29 cML_o3 rIL_o3 891 40 180 5463331 67702107 = (9543257, 232421757) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 184 58 58 26 242 3 29 cML_o3 rIL_o3 891 40 140 9543257 232421757 = (12212797, 443621377) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 184 58 58 26 242 3 29 cML_o3 rIL_o3 891 40 100 12212797 443621377 = (13462502, 589773237) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 184 58 58 26 242 3 29 cML_o3 rIL_o3 891 40 60 13462502 589773237 = (13636463, 615808424) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 184 58 58 26 242 3 29 cML_o3 rIL_o3 891 40 20 13636463 615808424 = (13636463, 615808424) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 184 58 58 26 242 3 29 cML_o3 rIL_o3 891 20 0 13636463 615808424 = (13636463, 615808424) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 184 58 58 26 242 3 = (13636463, 615808424) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 58 + 242 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win6.lo win6.hi 1 (win6.ones 3) = true := by
  change rowCheck 2451 2800 1 ⟨135, 184, 58, 58, 26, 3, 8729⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win6.o4: S=142, D=193, w=62, t=62, u=28, g=4, A=66269
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012, 1014]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994]
private theorem hMF_o4 : cFastB 62 62 28 255 62 62 = 1015 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1015 = 31 := by decide +kernel
private theorem hML_o4 : buildCMid 62 62 28 255 (nmin (193 + 1) 62) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1015 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 193 62 62 28 = (165445, 18442550, 6608665) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 142 62 62 28 80 114 0 = 822226 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 142 62 62 28 80 34 822226 = 5995280 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 142 62 62 28 34 0 5995280 = 6828595 := by decide +kernel
private theorem hTR_o4 : triRankFastB 142 193 62 62 28 = 6828595 := by
  apply triRankFastB_of_chunk
  rw [show 193 + 1 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 193 62 62 28 255 4 31 cML_o4 rIL_o4 1015 40 277 0 0 = (1020201, 8173359) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 193 62 62 28 255 4 31 cML_o4 rIL_o4 1015 40 237 1020201 8173359 = (6117367, 78549716) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 193 62 62 28 255 4 31 cML_o4 rIL_o4 1015 40 197 6117367 78549716 = (11128094, 272007908) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 193 62 62 28 255 4 31 cML_o4 rIL_o4 1015 40 157 11128094 272007908 = (14545114, 535407948) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 193 62 62 28 255 4 31 cML_o4 rIL_o4 1015 40 117 14545114 535407948 = (16338979, 742614791) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 193 62 62 28 255 4 31 cML_o4 rIL_o4 1015 40 77 16338979 742614791 = (16735399, 802106153) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 193 62 62 28 255 4 31 cML_o4 rIL_o4 1015 40 37 16735399 802106153 = (16735925, 802203986) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 193 62 62 28 255 4 31 cML_o4 rIL_o4 1015 37 0 16735925 802203986 = (16735925, 802203986) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 193 62 62 28 255 4 = (16735925, 802203986) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 62 + 255 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win6.lo win6.hi 1 (win6.ones 4) = true := by
  change rowCheck 2451 2800 1 ⟨142, 193, 62, 62, 28, 4, 66269⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win6.o5: S=155, D=210, w=67, t=67, u=30, g=5, A=10115
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 743, 772, 800, 827, 853, 878, 902, 925, 947, 968, 988, 1007, 1025, 1042, 1058, 1073, 1087, 1100, 1112, 1123, 1133, 1142, 1150, 1157, 1163, 1168, 1172, 1175, 1177]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145]
private theorem hMF_o5 : cFastB 67 67 30 277 67 67 = 1178 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1178 = 34 := by decide +kernel
private theorem hML_o5 : buildCMid 67 67 30 277 (nmin (210 + 1) 67) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1178 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 210 67 67 30 = (209095, 25339369, 9024813) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 155 67 67 30 80 131 0 = 882395 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 155 67 67 30 80 51 882395 = 6933020 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 155 67 67 30 51 0 6933020 = 9467420 := by decide +kernel
private theorem hTR_o5 : triRankFastB 155 210 67 67 30 = 9467420 := by
  apply triRankFastB_of_chunk
  rw [show 210 + 1 = 80 + 131 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 131 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 210 67 67 30 277 5 34 cML_o5 rIL_o5 1178 40 304 0 0 = (1115401, 10047784) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 210 67 67 30 277 5 34 cML_o5 rIL_o5 1178 40 264 1115401 10047784 = (7148101, 94607010) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 210 67 67 30 277 5 34 cML_o5 rIL_o5 1178 40 224 7148101 94607010 = (13776791, 333954244) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 210 67 67 30 277 5 34 cML_o5 rIL_o5 1178 40 184 13776791 333954244 = (18586111, 689859544) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 210 67 67 30 277 5 34 cML_o5 rIL_o5 1178 40 144 18586111 689859544 = (21510631, 1020566444) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 210 67 67 30 277 5 34 cML_o5 rIL_o5 1178 40 104 21510631 1020566444 = (22612675, 1185918502) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 210 67 67 30 277 5 34 cML_o5 rIL_o5 1178 40 64 22612675 1185918502 = (22685759, 1199269905) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 210 67 67 30 277 5 34 cML_o5 rIL_o5 1178 40 24 22685759 1199269905 = (22685759, 1199269905) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 210 67 67 30 277 5 34 cML_o5 rIL_o5 1178 24 0 22685759 1199269905 = (22685759, 1199269905) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 210 67 67 30 277 5 = (22685759, 1199269905) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 67 + 277 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win6.lo win6.hi 1 (win6.ones 5) = true := by
  change rowCheck 2451 2800 1 ⟨155, 210, 67, 67, 30, 5, 10115⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win6.o6: S=162, D=220, w=71, t=71, u=31, g=6, A=50114
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 752, 784, 816, 847, 877, 906, 934, 961, 987, 1012, 1036, 1059, 1081, 1102, 1122, 1141, 1159, 1176, 1192, 1207, 1221, 1234, 1246, 1257, 1267, 1276, 1284, 1291, 1297, 1302, 1306, 1309, 1311]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306]
private theorem hMF_o6 : cFastB 71 71 31 291 71 71 = 1312 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1312 = 36 := by decide +kernel
private theorem hML_o6 : buildCMid 71 71 31 291 (nmin (220 + 1) 71) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1312 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 220 71 71 31 = (243376, 30943520, 11104560) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 162 71 71 31 80 141 0 = 933957 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 162 71 71 31 80 61 933957 = 7463248 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 162 71 71 31 61 0 7463248 = 11455085 := by decide +kernel
private theorem hTR_o6 : triRankFastB 162 220 71 71 31 = 11455085 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 220 71 71 31 291 6 36 cML_o6 rIL_o6 1312 40 322 0 0 = (1168951, 11697236) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 220 71 71 31 291 6 36 cML_o6 rIL_o6 1312 40 282 1168951 11697236 = (7765734, 107799506) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 220 71 71 31 291 6 36 cML_o6 rIL_o6 1312 40 242 7765734 107799506 = (15652703, 381234124) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 220 71 71 31 291 6 36 cML_o6 rIL_o6 1312 40 202 15652703 381234124 = (21546246, 805142001) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 220 71 71 31 291 6 36 cML_o6 rIL_o6 1312 40 162 21546246 805142001 = (25340646, 1227162681) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 220 71 71 31 291 6 36 cML_o6 rIL_o6 1312 40 122 25340646 1227162681 = (27058422, 1483205540) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 220 71 71 31 291 6 36 cML_o6 rIL_o6 1312 40 82 27058422 1483205540 = (27295221, 1526488173) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 220 71 71 31 291 6 36 cML_o6 rIL_o6 1312 40 42 27295221 1526488173 = (27295221, 1526488173) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 220 71 71 31 291 6 36 cML_o6 rIL_o6 1312 40 2 27295221 1526488173 = (27295221, 1526488173) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 220 71 71 31 291 6 36 cML_o6 rIL_o6 1312 2 0 27295221 1526488173 = (27295221, 1526488173) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 220 71 71 31 291 6 = (27295221, 1526488173) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 71 + 291 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win6.lo win6.hi 1 (win6.ones 6) = true := by
  change rowCheck 2451 2800 1 ⟨162, 220, 71, 71, 31, 6, 50114⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win6.o7: S=171, D=233, w=74, t=74, u=33, g=7, A=59402
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 867, 900, 932, 963, 993, 1022, 1050, 1077, 1103, 1128, 1152, 1175, 1197, 1218, 1238, 1257, 1275, 1292, 1308, 1323, 1337, 1350, 1362, 1373, 1383, 1392, 1400, 1407, 1413, 1418, 1422, 1425, 1427]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398]
private theorem hMF_o7 : cFastB 74 74 33 307 74 74 = 1428 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1428 = 37 := by decide +kernel
private theorem hML_o7 : buildCMid 74 74 33 307 (nmin (233 + 1) 74) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1428 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 233 74 74 33 = (281316, 37804039, 13413799) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 171 74 74 33 80 154 0 = 917527 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 171 74 74 33 80 74 917527 = 7644948 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 171 74 74 33 74 0 7644948 = 13947545 := by decide +kernel
private theorem hTR_o7 : triRankFastB 171 233 74 74 33 = 13947545 := by
  apply triRankFastB_of_chunk
  rw [show 233 + 1 = 80 + 154 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 154 = 80 + 74 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 233 74 74 33 307 7 37 cML_o7 rIL_o7 1428 40 341 0 0 = (1240351, 13649655) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 233 74 74 33 307 7 37 cML_o7 rIL_o7 1428 40 301 1240351 13649655 = (8446592, 123684253) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 233 74 74 33 307 7 37 cML_o7 rIL_o7 1428 40 261 8446592 123684253 = (17738903, 438611565) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 233 74 74 33 307 7 37 cML_o7 rIL_o7 1428 40 221 17738903 438611565 = (24888140, 944179086) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 233 74 74 33 307 7 37 cML_o7 rIL_o7 1428 40 181 24888140 944179086 = (29752900, 1480178046) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 233 74 74 33 307 7 37 cML_o7 rIL_o7 1428 40 141 29752900 1480178046 = (32335191, 1864258135) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 233 74 74 33 307 7 37 cML_o7 rIL_o7 1428 40 101 32335191 1864258135 = (32964881, 1980387968) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 233 74 74 33 307 7 37 cML_o7 rIL_o7 1428 40 61 32964881 1980387968 = (32969107, 1981318363) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 233 74 74 33 307 7 37 cML_o7 rIL_o7 1428 40 21 32969107 1981318363 = (32969107, 1981318363) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 233 74 74 33 307 7 37 cML_o7 rIL_o7 1428 21 0 32969107 1981318363 = (32969107, 1981318363) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 233 74 74 33 307 7 = (32969107, 1981318363) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 74 + 307 = 40 + 341 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 341 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win6.lo win6.hi 1 (win6.ones 7) = true := by
  change rowCheck 2451 2800 1 ⟨171, 233, 74, 74, 33, 7, 59402⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win6.o8: S=183, D=248, w=80, t=80, u=35, g=8, A=12072
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1026, 1061, 1095, 1128, 1160, 1191, 1221, 1250, 1278, 1305, 1331, 1356, 1380, 1403, 1425, 1446, 1466, 1485, 1503, 1520, 1536, 1551, 1565, 1578, 1590, 1601, 1611, 1620, 1628, 1635, 1641, 1646, 1650, 1653, 1655]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614]
private theorem hMF_o8 : cFastB 80 80 35 328 80 80 = 1656 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1656 = 40 := by decide +kernel
private theorem hML_o8 : buildCMid 80 80 35 328 (nmin (248 + 1) 80) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1656 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 248 80 80 35 = (346104, 49603686, 17806470) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 183 80 80 35 80 169 0 = 1053937 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 183 80 80 35 80 89 1053937 = 8551755 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 183 80 80 35 80 9 8551755 = 18413976 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 183 80 80 35 9 0 18413976 = 18443181 := by decide +kernel
private theorem hTR_o8 : triRankFastB 183 248 80 80 35 = 18443181 := by
  apply triRankFastB_of_chunk
  rw [show 248 + 1 = 80 + 169 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 169 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 248 80 80 35 328 8 40 cML_o8 rIL_o8 1656 40 368 0 0 = (1323651, 15887352) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 248 80 80 35 328 8 40 cML_o8 rIL_o8 1656 40 328 1323651 15887352 = (9191861, 142013131) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 248 80 80 35 328 8 40 cML_o8 rIL_o8 1656 40 288 9191861 142013131 = (20958977, 508535942) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 248 80 80 35 328 8 40 cML_o8 rIL_o8 1656 40 248 20958977 508535942 = (30343219, 1131435573) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 248 80 80 35 328 8 40 cML_o8 rIL_o8 1656 40 208 30343219 1131435573 = (37081979, 1845129493) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 248 80 80 35 328 8 40 cML_o8 rIL_o8 1656 40 168 37081979 1845129493 = (41171139, 2438173813) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 248 80 80 35 328 8 40 cML_o8 rIL_o8 1656 40 128 41171139 2438173813 = (42729779, 2722500073) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 248 80 80 35 328 8 40 cML_o8 rIL_o8 1656 40 88 42729779 2722500073 = (42856360, 2749884750) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 248 80 80 35 328 8 40 cML_o8 rIL_o8 1656 40 48 42856360 2749884750 = (42856360, 2749884750) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 248 80 80 35 328 8 40 cML_o8 rIL_o8 1656 40 8 42856360 2749884750 = (42856360, 2749884750) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 248 80 80 35 328 8 40 cML_o8 rIL_o8 1656 8 0 42856360 2749884750 = (42856360, 2749884750) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 248 80 80 35 328 8 = (42856360, 2749884750) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 80 + 328 = 40 + 368 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 368 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win6.lo win6.hi 1 (win6.ones 8) = true := by
  change rowCheck 2451 2800 1 ⟨183, 248, 80, 80, 35, 8, 12072⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win6.o9: S=159, D=219, w=73, t=73, u=32, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 890, 921, 951, 980, 1008, 1035, 1061, 1086, 1110, 1133, 1155, 1176, 1196, 1215, 1233, 1250, 1266, 1281, 1295, 1308, 1320, 1331, 1341, 1350, 1358, 1365, 1371, 1376, 1380, 1383, 1385]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366]
private theorem hMF_o9 : cFastB 73 73 32 292 73 73 = 1386 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1386 = 37 := by decide +kernel
private theorem hML_o9 : buildCMid 73 73 32 292 (nmin (219 + 1) 73) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1386 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 219 73 73 32 = (254331, 32326140, 11925023) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 159 73 73 32 80 140 0 = 945060 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 159 73 73 32 80 60 945060 = 7627598 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 159 73 73 32 60 0 7627598 = 11459447 := by decide +kernel
private theorem hTR_o9 : triRankFastB 159 219 73 73 32 = 11459447 := by
  apply triRankFastB_of_chunk
  rw [show 219 + 1 = 80 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 140 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 219 73 73 32 292 1 37 cML_o9 rIL_o9 1386 40 325 0 0 = (1192751, 5970837) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 219 73 73 32 292 1 37 cML_o9 rIL_o9 1386 40 285 1192751 5970837 = (8047168, 69283963) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 219 73 73 32 292 1 37 cML_o9 rIL_o9 1386 40 245 8047168 69283963 = (16859888, 283342109) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 219 73 73 32 292 1 37 cML_o9 rIL_o9 1386 40 205 16859888 283342109 = (23771748, 681047349) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 219 73 73 32 292 1 37 cML_o9 rIL_o9 1386 40 165 23771748 681047349 = (28473188, 1135822769) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 219 73 73 32 292 1 37 cML_o9 rIL_o9 1386 40 125 28473188 1135822769 = (30964354, 1472238826) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 219 73 73 32 292 1 37 cML_o9 rIL_o9 1386 40 85 30964354 1472238826 = (31588944, 1578677312) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 219 73 73 32 292 1 37 cML_o9 rIL_o9 1386 40 45 31588944 1578677312 = (31594154, 1579747669) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 219 73 73 32 292 1 37 cML_o9 rIL_o9 1386 40 5 31594154 1579747669 = (31594154, 1579747669) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 219 73 73 32 292 1 37 cML_o9 rIL_o9 1386 5 0 31594154 1579747669 = (31594154, 1579747669) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 219 73 73 32 292 1 = (31594154, 1579747669) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 73 + 292 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 325 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win6.lo win6.hi 1 (win6.ones 9) = true := by
  change rowCheck 2451 2800 1 ⟨159, 219, 73, 73, 32, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win6.h0: S=42, D=57, w=17, t=17, u=8, g=1, A=75
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 62, 69, 75, 80, 84, 87, 89]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem hMF_h0 : cFastB 17 17 8 74 17 17 = 90 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 90 = 9 := by decide +kernel
private theorem hML_h0 : buildCMid 17 17 8 74 (nmin (57 + 1) 17) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 90 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 57 17 17 8 = (4455, 145230, 48405) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 42 17 17 8 58 0 0 = 56024 := by decide +kernel
private theorem hTR_h0 : triRankFastB 42 57 17 17 8 = 56024 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 57 17 17 8 74 1 9 cML_h0 rIL_h0 90 40 51 0 0 = (102666, 954668) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 57 17 17 8 74 1 9 cML_h0 rIL_h0 90 40 11 102666 954668 = (134414, 1981388) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 57 17 17 8 74 1 9 cML_h0 rIL_h0 90 11 0 134414 1981388 = (134414, 1981388) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 57 17 17 8 74 1 = (134414, 1981388) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 17 + 74 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win6.lo win6.hi 2 (win6.h0) = true := by
  change rowCheck 2451 2800 2 ⟨42, 57, 17, 17, 8, 1, 75⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win6.h1: S=111, D=151, w=48, t=48, u=22, g=14, A=149
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615]
private theorem hMF_h1 : cFastB 48 48 22 199 48 48 = 621 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_h1 : buildCMid 48 48 22 199 (nmin (151 + 1) 48) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 14 621 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 151 48 48 22 = (79488, 6922701, 2458010) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 111 48 48 22 80 72 0 = 645484 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 111 48 48 22 72 0 645484 = 2570950 := by decide +kernel
private theorem hTR_h1 : triRankFastB 111 151 48 48 22 = 2570950 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 151 48 48 22 199 14 24 cML_h1 rIL_h1 621 40 207 0 0 = (710801, 12814541) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 151 48 48 22 199 14 24 cML_h1 rIL_h1 621 40 167 710801 12814541 = (3019074, 85305170) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 151 48 48 22 199 14 24 cML_h1 rIL_h1 621 40 127 3019074 85305170 = (4440854, 183150350) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 151 48 48 22 199 14 24 cML_h1 rIL_h1 621 40 87 4440854 183150350 = (4886314, 229931474) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 151 48 48 22 199 14 24 cML_h1 rIL_h1 621 40 47 4886314 229931474 = (4890104, 230457121) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 151 48 48 22 199 14 24 cML_h1 rIL_h1 621 40 7 4890104 230457121 = (4890104, 230457121) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 151 48 48 22 199 14 24 cML_h1 rIL_h1 621 7 0 4890104 230457121 = (4890104, 230457121) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 151 48 48 22 199 14 = (4890104, 230457121) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 48 + 199 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win6.lo win6.hi 2 (win6.h1) = true := by
  change rowCheck 2451 2800 2 ⟨111, 151, 48, 48, 22, 14, 149⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win6_ok : windowCheck win6 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
