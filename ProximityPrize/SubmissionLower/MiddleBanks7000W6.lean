import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win6.o0: S=114, D=155, w=49, t=49, u=22, g=0, A=12899
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 413, 434, 454, 473, 491, 508, 524, 539, 553, 566, 578, 589, 599, 608, 616, 623, 629, 634, 638, 641, 643]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600, 625]
private theorem hMF_o0 : cFastB 49 49 22 204 49 49 = 644 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 644 = 25 := by decide +kernel
private theorem hML_o0 : buildCMid 49 49 22 204 (nmin (155 + 1) 49) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 644 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 155 49 49 22 = (84686, 7565390, 2669840) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 114 49 49 22 80 76 0 = 650884 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 114 49 49 22 76 0 650884 = 2817303 := by decide +kernel
private theorem hTR_o0 : triRankFastB 114 155 49 49 22 = 2817303 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 213 0 0 = (817901, 3288829) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 173 817901 3288829 = (3776075, 39281205) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 133 3776075 39281205 = (6036310, 134432268) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 93 6036310 134432268 = (7268854, 233670324) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 53 7268854 233670324 = (7564054, 267537179) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 13 7564054 267537179 = (7564490, 267601918) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 13 0 7564490 267601918 = (7564490, 267601918) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 155 49 49 22 204 0 = (7564490, 267601918) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 49 + 204 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  exact hPK_o0_6
private theorem row_o0_ok : rowCheck win6.lo win6.hi 1 (win6.ones 0) = true := by
  change rowCheck 1661 1780 1 ⟨114, 155, 49, 49, 22, 0, 12899⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win6.o1: S=121, D=165, w=53, t=53, u=24, g=1, A=22681
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726]
private theorem hMF_o1 : cFastB 53 53 24 218 53 53 = 750 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 53 53 24 218 (nmin (165 + 1) 53) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 750 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 165 53 53 24 = (104625, 9970250, 3570175) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 121 53 53 24 80 86 0 = 706242 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 121 53 53 24 80 6 706242 = 3661025 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 121 53 53 24 6 0 3661025 = 3667591 := by decide +kernel
private theorem hTR_o1 : triRankFastB 121 165 53 53 24 = 3667591 := by
  apply triRankFastB_of_chunk
  rw [show 165 + 1 = 80 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 86 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 165 53 53 24 218 1 27 cML_o1 rIL_o1 750 40 231 0 0 = (871451, 4373031) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 165 53 53 24 218 1 27 cML_o1 rIL_o1 750 40 191 871451 4373031 = (4425615, 48161200) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 165 53 53 24 218 1 27 cML_o1 rIL_o1 750 40 151 4425615 48161200 = (7350381, 166775936) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 165 53 53 24 218 1 27 cML_o1 rIL_o1 750 40 111 7350381 166775936 = (9082341, 303850156) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 165 53 53 24 218 1 27 cML_o1 rIL_o1 750 40 71 9082341 303850156 = (9660372, 370412435) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 165 53 53 24 218 1 27 cML_o1 rIL_o1 750 40 31 9660372 370412435 = (9677336, 372898954) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 165 53 53 24 218 1 27 cML_o1 rIL_o1 750 31 0 9677336 372898954 = (9677336, 372898954) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 165 53 53 24 218 1 = (9677336, 372898954) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 53 + 218 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win6.lo win6.hi 1 (win6.ones 1) = true := by
  change rowCheck 1661 1780 1 ⟨121, 165, 53, 53, 24, 1, 22681⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win6.o2: S=129, D=175, w=56, t=56, u=26, g=2, A=22743
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832]
private theorem hMF_o2 : cFastB 56 56 26 231 56 56 = 837 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 56 56 26 231 (nmin (175 + 1) 56) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 837 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 175 56 56 26 = (123876, 12514545, 4476330) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 129 56 56 26 80 96 0 = 757182 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 129 56 56 26 80 16 757182 = 4566747 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 129 56 56 26 16 0 4566747 = 4662831 := by decide +kernel
private theorem hTR_o2 : triRankFastB 129 175 56 56 26 = 4662831 := by
  apply triRankFastB_of_chunk
  rw [show 175 + 1 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 175 56 56 26 231 2 28 cML_o2 rIL_o2 837 40 247 0 0 = (925001, 5564333) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 175 56 56 26 231 2 28 cML_o2 rIL_o2 837 40 207 925001 5564333 = (5014382, 57803954) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 175 56 56 26 231 2 28 cML_o2 rIL_o2 837 40 167 5014382 57803954 = (8589867, 200549242) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 175 56 56 26 231 2 28 cML_o2 rIL_o2 837 40 127 8589867 200549242 = (10838447, 377249222) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 175 56 56 26 231 2 28 cML_o2 rIL_o2 837 40 87 10838447 377249222 = (11766092, 484594579) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 175 56 56 26 231 2 28 cML_o2 rIL_o2 837 40 47 11766092 484594579 = (11843208, 495960309) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 175 56 56 26 231 2 28 cML_o2 rIL_o2 837 40 7 11843208 495960309 = (11843208, 495960309) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 175 56 56 26 231 2 28 cML_o2 rIL_o2 837 7 0 11843208 495960309 = (11843208, 495960309) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 175 56 56 26 231 2 = (11843208, 495960309) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 56 + 231 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win6.lo win6.hi 1 (win6.ones 2) = true := by
  change rowCheck 1661 1780 1 ⟨129, 175, 56, 56, 26, 2, 22743⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win6.o3: S=136, D=185, w=59, t=59, u=27, g=3, A=42109
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912]
private theorem hMF_o3 : cFastB 59 59 27 244 59 59 = 924 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_o3 : buildCMid 59 59 27 244 (nmin (185 + 1) 59) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 924 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 185 59 59 27 = (144606, 15436960, 5502140) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 136 59 59 27 80 106 0 = 775054 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 136 59 59 27 80 26 775054 = 5334574 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 136 59 59 27 26 0 5334574 = 5718685 := by decide +kernel
private theorem hTR_o3 : triRankFastB 136 185 59 59 27 = 5718685 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 185 59 59 27 244 3 30 cML_o3 rIL_o3 924 40 263 0 0 = (978551, 6862735) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 185 59 59 27 244 3 30 cML_o3 rIL_o3 924 40 223 978551 6862735 = (5601872, 68269264) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 185 59 59 27 244 3 30 cML_o3 rIL_o3 924 40 183 5601872 68269264 = (9892200, 236899353) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 185 59 59 27 244 3 30 cML_o3 rIL_o3 924 40 143 9892200 236899353 = (12723920, 457571633) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 185 59 59 27 244 3 30 cML_o3 rIL_o3 924 40 103 12723920 457571633 = (14081981, 614934905) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 185 59 59 27 244 3 30 cML_o3 rIL_o3 924 40 63 14081981 614934905 = (14291912, 646193965) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 185 59 59 27 244 3 30 cML_o3 rIL_o3 924 40 23 14291912 646193965 = (14291912, 646193965) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 185 59 59 27 244 3 30 cML_o3 rIL_o3 924 23 0 14291912 646193965 = (14291912, 646193965) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 185 59 59 27 244 3 = (14291912, 646193965) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 59 + 244 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win6.lo win6.hi 1 (win6.ones 3) = true := by
  change rowCheck 1661 1780 1 ⟨136, 185, 59, 59, 27, 3, 42109⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win6.o4: S=144, D=196, w=62, t=62, u=28, g=4, A=29795
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012, 1014]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994]
private theorem hMF_o4 : cFastB 62 62 28 258 62 62 = 1015 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1015 = 31 := by decide +kernel
private theorem hML_o4 : buildCMid 62 62 28 258 (nmin (196 + 1) 62) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1015 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 196 62 62 28 = (168490, 19036325, 6733510) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 144 62 62 28 80 117 0 = 791328 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 144 62 62 28 80 37 791328 = 6001404 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 144 62 62 28 37 0 6001404 = 7057064 := by decide +kernel
private theorem hTR_o4 : triRankFastB 144 196 62 62 28 = 7057064 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 196 62 62 28 258 4 31 cML_o4 rIL_o4 1015 40 280 0 0 = (1038051, 8315676) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 196 62 62 28 258 4 31 cML_o4 rIL_o4 1015 40 240 1038051 8315676 = (6236122, 80078420) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 196 62 62 28 258 4 31 cML_o4 rIL_o4 1015 40 200 6236122 80078420 = (11368649, 278357831) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 196 62 62 28 258 4 31 cML_o4 rIL_o4 1015 40 160 11368649 278357831 = (14907469, 551360211) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 196 62 62 28 258 4 31 cML_o4 rIL_o4 1015 40 120 14907469 551360211 = (16822540, 772959059) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 196 62 62 28 258 4 31 cML_o4 rIL_o4 1015 40 80 16822540 772959059 = (17295890, 844312811) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 196 62 62 28 258 4 31 cML_o4 rIL_o4 1015 40 40 17295890 844312811 = (17298224, 844745115) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 196 62 62 28 258 4 31 cML_o4 rIL_o4 1015 40 0 17298224 844745115 = (17298224, 844745115) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 196 62 62 28 258 4 = (17298224, 844745115) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 62 + 258 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win6.lo win6.hi 1 (win6.ones 4) = true := by
  change rowCheck 1661 1780 1 ⟨144, 196, 62, 62, 28, 4, 29795⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win6.o5: S=150, D=204, w=65, t=65, u=30, g=5, A=28870
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111]
private theorem hMF_o5 : cFastB 65 65 30 269 65 65 = 1116 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem hML_o5 : buildCMid 65 65 30 269 (nmin (204 + 1) 65) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1116 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 204 65 65 30 = (192510, 22659450, 8078910) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 150 65 65 30 80 125 0 = 842564 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 150 65 65 30 80 45 842564 = 6576940 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 150 65 65 30 45 0 6576940 = 8395095 := by decide +kernel
private theorem hTR_o5 : triRankFastB 150 204 65 65 30 = 8395095 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 204 65 65 30 269 5 33 cML_o5 rIL_o5 1116 40 294 0 0 = (1079701, 9727450) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 204 65 65 30 269 5 33 cML_o5 rIL_o5 1116 40 254 1079701 9727450 = (6767204, 91156886) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 204 65 65 30 269 5 33 cML_o5 rIL_o5 1116 40 214 6767204 91156886 = (12744255, 316961816) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 204 65 65 30 269 5 33 cML_o5 rIL_o5 1116 40 174 12744255 316961816 = (16980615, 639199096) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 204 65 65 30 269 5 33 cML_o5 rIL_o5 1116 40 134 16980615 639199096 = (19431375, 920905176) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 204 65 65 30 269 5 33 cML_o5 rIL_o5 1116 40 94 19431375 920905176 = (20207100, 1038147976) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 204 65 65 30 269 5 33 cML_o5 rIL_o5 1116 40 54 20207100 1038147976 = (20229556, 1042279897) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 204 65 65 30 269 5 33 cML_o5 rIL_o5 1116 40 14 20229556 1042279897 = (20229556, 1042279897) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 204 65 65 30 269 5 33 cML_o5 rIL_o5 1116 14 0 20229556 1042279897 = (20229556, 1042279897) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 204 65 65 30 269 5 = (20229556, 1042279897) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 65 + 269 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win6.lo win6.hi 1 (win6.ones 5) = true := by
  change rowCheck 1661 1780 1 ⟨150, 204, 65, 65, 30, 5, 28870⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win6.o6: S=157, D=213, w=68, t=68, u=31, g=6, A=35121
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 751, 781, 810, 838, 865, 891, 916, 940, 963, 985, 1006, 1026, 1045, 1063, 1080, 1096, 1111, 1125, 1138, 1150, 1161, 1171, 1180, 1188, 1195, 1201, 1206, 1210, 1213, 1215]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197]
private theorem hMF_o6 : cFastB 68 68 31 281 68 68 = 1216 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1216 = 34 := by decide +kernel
private theorem hML_o6 : buildCMid 68 68 31 281 (nmin (213 + 1) 68) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1216 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 213 68 68 31 = (218880, 26906736, 9602592) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 157 68 68 31 80 134 0 = 890687 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 157 68 68 31 80 54 890687 = 7076399 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 157 68 68 31 54 0 7076399 = 10017523 := by decide +kernel
private theorem hTR_o6 : triRankFastB 157 213 68 68 31 = 10017523 := by
  apply triRankFastB_of_chunk
  rw [show 213 + 1 = 80 + 134 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 134 = 80 + 54 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 213 68 68 31 281 6 34 cML_o6 rIL_o6 1216 40 309 0 0 = (1127301, 11281863) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 213 68 68 31 281 6 34 cML_o6 rIL_o6 1216 40 269 1127301 11281863 = (7308022, 103453982) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 213 68 68 31 281 6 34 cML_o6 rIL_o6 1216 40 229 7308022 103453982 = (14228694, 359664553) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 213 68 68 31 281 6 34 cML_o6 rIL_o6 1216 40 189 14228694 359664553 = (19267894, 737714953) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 213 68 68 31 281 6 34 cML_o6 rIL_o6 1216 40 149 19267894 737714953 = (22361494, 1090869353) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 213 68 68 31 281 6 34 cML_o6 rIL_o6 1216 40 109 22361494 1090869353 = (23563139, 1272683723) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 213 68 68 31 281 6 34 cML_o6 rIL_o6 1216 40 69 23563139 1272683723 = (23653450, 1289311564) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 213 68 68 31 281 6 34 cML_o6 rIL_o6 1216 40 29 23653450 1289311564 = (23653450, 1289311564) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 213 68 68 31 281 6 34 cML_o6 rIL_o6 1216 29 0 23653450 1289311564 = (23653450, 1289311564) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 213 68 68 31 281 6 = (23653450, 1289311564) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 68 + 281 = 40 + 309 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 309 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win6.lo win6.hi 1 (win6.ones 6) = true := by
  change rowCheck 1661 1780 1 ⟨157, 213, 68, 68, 31, 6, 35121⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win6.o7: S=163, D=222, w=71, t=71, u=32, g=7, A=26905
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 824, 855, 885, 914, 942, 969, 995, 1020, 1044, 1067, 1089, 1110, 1130, 1149, 1167, 1184, 1200, 1215, 1229, 1242, 1254, 1265, 1275, 1284, 1292, 1299, 1305, 1310, 1314, 1317, 1319]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285]
private theorem hMF_o7 : cFastB 71 71 32 293 71 71 = 1320 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1320 = 36 := by decide +kernel
private theorem hML_o7 : buildCMid 71 71 32 293 (nmin (222 + 1) 71) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1320 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 222 71 71 32 = (247500, 31717840, 11328680) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 163 71 71 32 80 143 0 = 904742 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 163 71 71 32 80 63 904742 = 7385529 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 163 71 71 32 63 0 7385529 = 11692379 := by decide +kernel
private theorem hTR_o7 : triRankFastB 163 222 71 71 32 = 11692379 := by
  apply triRankFastB_of_chunk
  rw [show 222 + 1 = 80 + 143 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 143 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 222 71 71 32 293 7 36 cML_o7 rIL_o7 1320 40 324 0 0 = (1174901, 12931476) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 222 71 71 32 293 7 36 cML_o7 rIL_o7 1320 40 284 1174901 12931476 = (7826434, 116464244) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 222 71 71 32 293 7 36 cML_o7 rIL_o7 1320 40 244 7826434 116464244 = (15781777, 404915049) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 222 71 71 32 293 7 36 cML_o7 rIL_o7 1320 40 204 15781777 404915049 = (21713812, 843370776) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 222 71 71 32 293 7 36 cML_o7 rIL_o7 1320 40 164 21713812 843370776 = (25533852, 1275909216) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 222 71 71 32 293 7 36 cML_o7 rIL_o7 1320 40 124 25533852 1275909216 = (27262430, 1537099226) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 222 71 71 32 293 7 36 cML_o7 rIL_o7 1320 40 84 27262430 1537099226 = (27497676, 1580585922) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 222 71 71 32 293 7 36 cML_o7 rIL_o7 1320 40 44 27497676 1580585922 = (27497676, 1580585922) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 222 71 71 32 293 7 36 cML_o7 rIL_o7 1320 40 4 27497676 1580585922 = (27497676, 1580585922) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 222 71 71 32 293 7 36 cML_o7 rIL_o7 1320 4 0 27497676 1580585922 = (27497676, 1580585922) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 222 71 71 32 293 7 = (27497676, 1580585922) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 71 + 293 = 40 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 324 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win6.lo win6.hi 1 (win6.ones 7) = true := by
  change rowCheck 1661 1780 1 ⟨163, 222, 71, 71, 32, 7, 26905⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win6.o8: S=169, D=230, w=74, t=74, u=33, g=8, A=36164
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 867, 900, 932, 963, 993, 1022, 1050, 1077, 1103, 1128, 1152, 1175, 1197, 1218, 1238, 1257, 1275, 1292, 1308, 1323, 1337, 1350, 1362, 1373, 1383, 1392, 1400, 1407, 1413, 1418, 1422, 1425, 1427]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413]
private theorem hMF_o8 : cFastB 74 74 33 304 74 74 = 1428 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1428 = 37 := by decide +kernel
private theorem hML_o8 : buildCMid 74 74 33 304 (nmin (230 + 1) 74) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1428 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 230 74 74 33 = (277032, 36810151, 13204240) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 169 74 74 33 80 151 0 = 953332 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 169 74 74 33 80 71 953332 = 7783767 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 169 74 74 33 71 0 7783767 = 13566119 := by decide +kernel
private theorem hTR_o8 : triRankFastB 169 230 74 74 33 = 13566119 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 80 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 151 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 230 74 74 33 304 8 37 cML_o8 rIL_o8 1428 40 338 0 0 = (1216551, 14605050) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 230 74 74 33 304 8 37 cML_o8 rIL_o8 1428 40 298 1216551 14605050 = (8268334, 129485731) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 230 74 74 33 304 8 37 cML_o8 rIL_o8 1428 40 258 8268334 129485731 = (17295734, 449942778) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 230 74 74 33 304 8 37 cML_o8 rIL_o8 1428 40 218 17295734 449942778 = (24158254, 949075400) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 230 74 74 33 304 8 37 cML_o8 rIL_o8 1428 40 178 24158254 949075400 = (28736094, 1462563440) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 230 74 74 33 304 8 37 cML_o8 rIL_o8 1428 40 138 28736094 1462563440 = (31035365, 1808704170) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 230 74 74 33 304 8 37 cML_o8 rIL_o8 1428 40 98 31035365 1808704170 = (31494755, 1893984822) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 230 74 74 33 304 8 37 cML_o8 rIL_o8 1428 40 58 31494755 1893984822 = (31495000, 1894039797) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 230 74 74 33 304 8 37 cML_o8 rIL_o8 1428 40 18 31495000 1894039797 = (31495000, 1894039797) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 230 74 74 33 304 8 37 cML_o8 rIL_o8 1428 18 0 31495000 1894039797 = (31495000, 1894039797) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 230 74 74 33 304 8 = (31495000, 1894039797) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 74 + 304 = 40 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 338 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win6.lo win6.hi 1 (win6.ones 8) = true := by
  change rowCheck 1661 1780 1 ⟨169, 230, 74, 74, 33, 8, 36164⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win6.o9: S=138, D=188, w=60, t=60, u=27, g=1, A=790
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
private theorem row_o9_ok : rowCheck win6.lo win6.hi 1 (win6.ones 9) = true := by
  change rowCheck 1661 1780 1 ⟨138, 188, 60, 60, 27, 1, 790⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win6.h0: S=55, D=75, w=23, t=23, u=11, g=1, A=88
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 101, 111, 120, 128, 135, 141, 146, 150, 153, 155]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153]
private theorem hMF_h0 : cFastB 23 23 11 98 23 23 = 156 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 156 = 12 := by decide +kernel
private theorem hML_h0 : buildCMid 23 23 11 98 (nmin (75 + 1) 23) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 156 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 75 23 23 11 = (10062, 433160, 148564) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 55 23 23 11 76 0 0 = 163094 := by decide +kernel
private theorem hTR_h0 : triRankFastB 55 75 23 23 11 = 163094 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 75 23 23 11 98 1 12 cML_h0 rIL_h0 156 40 81 0 0 = (224471, 1633498) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 75 23 23 11 98 1 12 cML_h0 rIL_h0 156 40 41 224471 1633498 = (399926, 7170121) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 75 23 23 11 98 1 12 cML_h0 rIL_h0 156 40 1 399926 7170121 = (407458, 7624771) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 75 23 23 11 98 1 12 cML_h0 rIL_h0 156 1 0 407458 7624771 = (407458, 7624771) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 75 23 23 11 98 1 = (407458, 7624771) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 23 + 98 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win6.lo win6.hi 2 (win6.h0) = true := by
  change rowCheck 1661 1780 2 ⟨55, 75, 23, 23, 11, 1, 88⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win6.h1: S=136, D=185, w=60, t=60, u=28, g=20, A=188
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814, 852, 891, 930]
private theorem hMF_h1 : cFastB 60 60 28 245 60 60 = 957 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem hML_h1 : buildCMid 60 60 28 245 (nmin (185 + 1) 60) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 20 957 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 185 60 60 28 = (149292, 15972011, 5781730) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 136 60 60 28 80 106 0 = 813721 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 136 60 60 28 80 26 813721 = 5502216 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 136 60 60 28 26 0 5502216 = 5886327 := by decide +kernel
private theorem hTR_h1 : triRankFastB 136 185 60 60 28 = 5886327 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 185 60 60 28 245 20 30 cML_h1 rIL_h1 957 40 265 0 0 = (877401, 21073239) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 185 60 60 28 245 20 30 cML_h1 rIL_h1 957 40 225 877401 21073239 = (4965296, 152694251) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 185 60 60 28 245 20 30 cML_h1 rIL_h1 957 40 185 4965296 152694251 = (8395276, 376782231) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 185 60 60 28 245 20 30 cML_h1 rIL_h1 957 40 145 8395276 376782231 = (10294056, 575153411) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 185 60 60 28 245 20 30 cML_h1 rIL_h1 957 40 105 10294056 575153411 = (10753605, 639562996) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 185 60 60 28 245 20 30 cML_h1 rIL_h1 957 40 65 10753605 639562996 = (10753923, 639619878) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 185 60 60 28 245 20 30 cML_h1 rIL_h1 957 40 25 10753923 639619878 = (10753923, 639619878) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 185 60 60 28 245 20 30 cML_h1 rIL_h1 957 25 0 10753923 639619878 = (10753923, 639619878) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 185 60 60 28 245 20 = (10753923, 639619878) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 60 + 245 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win6.lo win6.hi 2 (win6.h1) = true := by
  change rowCheck 1661 1780 2 ⟨136, 185, 60, 60, 28, 20, 188⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win6_ok : windowCheck win6 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
