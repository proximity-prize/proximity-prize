import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win10.o0: S=100, D=136, w=43, t=43, u=20, g=0, A=126830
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
private theorem row_o0_ok : rowCheck win10.lo win10.hi 1 (win10.ones 0) = true := by
  change rowCheck 3476 3542 1 ⟨100, 136, 43, 43, 20, 0, 126830⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win10.o1: S=115, D=156, w=50, t=49, u=23, g=1, A=51684
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647]
private theorem hMF_o1 : cFastB 50 49 23 206 49 50 = 671 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 671 = 25 := by decide +kernel
private theorem hML_o1 : buildCMid 50 49 23 206 (nmin (156 + 1) 49) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 671 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 156 50 49 23 = (88597, 7978667, 2852698) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 115 50 49 23 80 77 0 = 684864 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 115 50 49 23 77 0 684864 = 2975817 := by decide +kernel
private theorem hTR_o1 : triRankFastB 115 156 50 49 23 = 2975817 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 156 50 49 23 206 1 25 cML_o1 rIL_o1 671 40 216 0 0 = (817901, 4106730) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 156 50 49 23 206 1 25 cML_o1 rIL_o1 671 40 176 817901 4106730 = (3861031, 44498281) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 156 50 49 23 206 1 25 cML_o1 rIL_o1 671 40 136 3861031 44498281 = (6187658, 146089138) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 156 50 49 23 206 1 25 cML_o1 rIL_o1 671 40 96 6187658 146089138 = (7442912, 249100788) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 156 50 49 23 206 1 25 cML_o1 rIL_o1 671 40 56 7442912 249100788 = (7731792, 282645223) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 156 50 49 23 206 1 25 cML_o1 rIL_o1 671 40 16 7731792 282645223 = (7732036, 282681947) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 156 50 49 23 206 1 25 cML_o1 rIL_o1 671 16 0 7732036 282681947 = (7732036, 282681947) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 156 50 49 23 206 1 = (7732036, 282681947) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 50 + 206 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win10.lo win10.hi 1 (win10.ones 1) = true := by
  change rowCheck 3476 3542 1 ⟨115, 156, 50, 49, 23, 1, 51684⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win10.o2: S=128, D=174, w=56, t=56, u=26, g=2, A=29175
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832]
private theorem hMF_o2 : cFastB 56 56 26 230 56 56 = 837 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 56 56 26 230 (nmin (174 + 1) 56) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 837 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 174 56 56 26 = (123039, 12368070, 4445289) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 128 56 56 26 80 95 0 = 757182 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 128 56 56 26 80 15 757182 = 4498394 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 128 56 56 26 15 0 4498394 = 4578294 := by decide +kernel
private theorem hTR_o2 : triRankFastB 128 174 56 56 26 = 4578294 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 174 56 56 26 230 2 28 cML_o2 rIL_o2 837 40 246 0 0 = (919051, 5528794) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 174 56 56 26 230 2 28 cML_o2 rIL_o2 837 40 206 919051 5528794 = (4978463, 57384586) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 174 56 56 26 230 2 28 cML_o2 rIL_o2 837 40 166 4978463 57384586 = (8520468, 198750319) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 174 56 56 26 230 2 28 cML_o2 rIL_o2 837 40 126 8520468 198750319 = (10735568, 372743839) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 174 56 56 26 230 2 28 cML_o2 rIL_o2 837 40 86 10735568 372743839 = (11632334, 476399104) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 174 56 56 26 230 2 28 cML_o2 rIL_o2 837 40 46 11632334 476399104 = (11701273, 486546604) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 174 56 56 26 230 2 28 cML_o2 rIL_o2 837 40 6 11701273 486546604 = (11701273, 486546604) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 174 56 56 26 230 2 28 cML_o2 rIL_o2 837 6 0 11701273 486546604 = (11701273, 486546604) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 174 56 56 26 230 2 = (11701273, 486546604) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 56 + 230 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win10.lo win10.hi 1 (win10.ones 2) = true := by
  change rowCheck 3476 3542 1 ⟨128, 174, 56, 56, 26, 2, 29175⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win10.o3: S=144, D=196, w=62, t=62, u=28, g=3, A=10696
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012, 1014]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006]
private theorem hMF_o3 : cFastB 62 62 28 258 62 62 = 1015 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1015 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 62 62 28 258 (nmin (196 + 1) 62) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1015 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 196 62 62 28 = (168490, 19036325, 6733510) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 144 62 62 28 80 117 0 = 791328 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 144 62 62 28 80 37 791328 = 6001404 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 144 62 62 28 37 0 6001404 = 7057064 := by decide +kernel
private theorem hTR_o3 : triRankFastB 144 196 62 62 28 = 7057064 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 196 62 62 28 258 3 31 cML_o3 rIL_o3 1015 40 280 0 0 = (1044001, 7319114) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 196 62 62 28 258 3 31 cML_o3 rIL_o3 1015 40 240 1044001 7319114 = (6281204, 73600934) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 196 62 62 28 258 3 31 cML_o3 rIL_o3 1015 40 200 6281204 73600934 = (11500445, 264257300) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 196 62 62 28 258 3 31 cML_o3 rIL_o3 1015 40 160 11500445 264257300 = (15134905, 536069360) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 196 62 62 28 258 3 31 cML_o3 rIL_o3 1015 40 120 15134905 536069360 = (17145510, 764113940) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 196 62 62 28 258 3 31 cML_o3 rIL_o3 1015 40 80 17145510 764113940 = (17687810, 844779456) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 196 62 62 28 258 3 31 cML_o3 rIL_o3 1015 40 40 17687810 844779456 = (17693385, 845795706) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 196 62 62 28 258 3 31 cML_o3 rIL_o3 1015 40 0 17693385 845795706 = (17693385, 845795706) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 196 62 62 28 258 3 = (17693385, 845795706) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 62 + 258 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win10.lo win10.hi 1 (win10.ones 3) = true := by
  change rowCheck 3476 3542 1 ⟨144, 196, 62, 62, 28, 3, 10696⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win10.o4: S=157, D=214, w=68, t=68, u=30, g=4, A=12562
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 774, 803, 831, 858, 884, 909, 933, 956, 978, 999, 1019, 1038, 1056, 1073, 1089, 1104, 1118, 1131, 1143, 1154, 1164, 1173, 1181, 1188, 1194, 1199, 1203, 1206, 1208]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195]
private theorem hMF_o4 : cFastB 68 68 30 282 68 68 = 1209 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1209 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 68 68 30 282 (nmin (214 + 1) 68) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1209 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 214 68 68 30 = (218829, 27009866, 9575001) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 157 68 68 30 80 135 0 = 852088 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 157 68 68 30 80 55 852088 = 6921787 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 157 68 68 30 55 0 6921787 = 9960719 := by decide +kernel
private theorem hTR_o4 : triRankFastB 157 214 68 68 30 = 9960719 := by
  apply triRankFastB_of_chunk
  rw [show 214 + 1 = 80 + 135 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 135 = 80 + 55 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 214 68 68 30 282 4 34 cML_o4 rIL_o4 1209 40 310 0 0 = (1145151, 9169578) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 214 68 68 30 282 4 34 cML_o4 rIL_o4 1209 40 270 1145151 9169578 = (7421730, 89624784) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 214 68 68 30 282 4 34 cML_o4 rIL_o4 1209 40 230 7421730 89624784 = (14528013, 327203913) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 214 68 68 30 282 4 34 cML_o4 rIL_o4 1209 40 190 14528013 327203913 = (19795318, 699567120) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 214 68 68 30 282 4 34 cML_o4 rIL_o4 1209 40 150 19795318 699567120 = (23128258, 1065811760) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 214 68 68 30 282 4 34 cML_o4 rIL_o4 1209 40 110 23128258 1065811760 = (24559873, 1276776522) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 214 68 68 30 282 4 34 cML_o4 rIL_o4 1209 40 70 24559873 1276776522 = (24721257, 1305885104) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 214 68 68 30 282 4 34 cML_o4 rIL_o4 1209 40 30 24721257 1305885104 = (24721257, 1305885104) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 214 68 68 30 282 4 34 cML_o4 rIL_o4 1209 30 0 24721257 1305885104 = (24721257, 1305885104) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 214 68 68 30 282 4 = (24721257, 1305885104) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 68 + 282 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win10.lo win10.hi 1 (win10.ones 4) = true := by
  change rowCheck 3476 3542 1 ⟨157, 214, 68, 68, 30, 4, 12562⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win10.o5: S=166, D=226, w=72, t=72, u=34, g=5, A=96733
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 804, 837, 869, 900, 930, 959, 987, 1014, 1040, 1065, 1089, 1112, 1134, 1155, 1175, 1194, 1212, 1229, 1245, 1260, 1274, 1287, 1299, 1310, 1320, 1329, 1337, 1344, 1350, 1355, 1359, 1362, 1364]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361]
private theorem hMF_o5 : cFastB 72 72 34 298 72 72 = 1365 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1365 = 36 := by decide +kernel
private theorem hML_o5 : buildCMid 72 72 34 298 (nmin (226 + 1) 72) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1365 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 226 72 72 34 = (260715, 33997600, 12142025) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 166 72 72 34 80 147 0 = 915951 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 166 72 72 34 80 67 915951 = 7530645 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 166 72 72 34 67 0 7530645 = 12556365 := by decide +kernel
private theorem hTR_o5 : triRankFastB 166 226 72 72 34 = 12556365 := by
  apply triRankFastB_of_chunk
  rw [show 226 + 1 = 80 + 147 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 147 = 80 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 226 72 72 34 298 5 36 cML_o5 rIL_o5 1365 40 330 0 0 = (1210601, 10902008) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 226 72 72 34 298 5 36 cML_o5 rIL_o5 1365 40 290 1210601 10902008 = (8160486, 103735949) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 226 72 72 34 298 5 36 cML_o5 rIL_o5 1365 40 250 8160486 103735949 = (16824034, 379664320) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 226 72 72 34 298 5 36 cML_o5 rIL_o5 1365 40 210 16824034 379664320 = (23453110, 832697840) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 226 72 72 34 298 5 36 cML_o5 rIL_o5 1365 40 170 23453110 832697840 = (27898690, 1311539400) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 226 72 72 34 298 5 36 cML_o5 rIL_o5 1365 40 130 27898690 1311539400 = (30167050, 1642664420) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 226 72 72 34 298 5 36 cML_o5 rIL_o5 1365 40 90 30167050 1642664420 = (30654130, 1730777792) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 226 72 72 34 298 5 36 cML_o5 rIL_o5 1365 40 50 30654130 1730777792 = (30654926, 1730951308) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 226 72 72 34 298 5 36 cML_o5 rIL_o5 1365 40 10 30654926 1730951308 = (30654926, 1730951308) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 226 72 72 34 298 5 36 cML_o5 rIL_o5 1365 10 0 30654926 1730951308 = (30654926, 1730951308) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 226 72 72 34 298 5 = (30654926, 1730951308) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 72 + 298 = 40 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 330 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win10.lo win10.hi 1 (win10.ones 5) = true := by
  change rowCheck 3476 3542 1 ⟨166, 226, 72, 72, 34, 5, 96733⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win10.o6: S=181, D=246, w=79, t=79, u=35, g=6, A=17368
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1025, 1059, 1092, 1124, 1155, 1185, 1214, 1242, 1269, 1295, 1320, 1344, 1367, 1389, 1410, 1430, 1449, 1467, 1484, 1500, 1515, 1529, 1542, 1554, 1565, 1575, 1584, 1592, 1599, 1605, 1610, 1614, 1617, 1619]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618]
private theorem hMF_o6 : cFastB 79 79 35 325 79 79 = 1620 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1620 = 40 := by decide +kernel
private theorem hML_o6 : buildCMid 79 79 35 325 (nmin (246 + 1) 79) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1620 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 246 79 79 35 = (336150, 47761380, 17100210) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 181 79 79 35 80 167 0 = 1013064 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 181 79 79 35 80 87 1013064 = 8338440 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 181 79 79 35 80 7 8338440 = 17646984 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 181 79 79 35 7 0 17646984 = 17661810 := by decide +kernel
private theorem hTR_o6 : triRankFastB 181 246 79 79 35 = 17661810 := by
  apply triRankFastB_of_chunk
  rw [show 246 + 1 = 80 + 167 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 167 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 246 79 79 35 325 6 40 cML_o6 rIL_o6 1620 40 364 0 0 = (1323651, 13240050) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 246 79 79 35 325 6 40 cML_o6 rIL_o6 1620 40 324 1323651 13240050 = (9192001, 123602245) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 246 79 79 35 325 6 40 cML_o6 rIL_o6 1620 40 284 9192001 123602245 = (20760877, 456413354) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 246 79 79 35 325 6 40 cML_o6 rIL_o6 1620 40 244 20760877 456413354 = (30046883, 1043179668) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 246 79 79 35 325 6 40 cML_o6 rIL_o6 1620 40 204 30046883 1043179668 = (36747843, 1730958708) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 246 79 79 35 325 6 40 cML_o6 rIL_o6 1620 40 164 36747843 1730958708 = (40856803, 2313294548) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 246 79 79 35 325 6 40 cML_o6 rIL_o6 1620 40 124 40856803 2313294548 = (42481403, 2604200789) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 246 79 79 35 325 6 40 cML_o6 rIL_o6 1620 40 84 42481403 2604200789 = (42634068, 2636685076) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 246 79 79 35 325 6 40 cML_o6 rIL_o6 1620 40 44 42634068 2636685076 = (42634068, 2636685076) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 246 79 79 35 325 6 40 cML_o6 rIL_o6 1620 40 4 42634068 2636685076 = (42634068, 2636685076) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 246 79 79 35 325 6 40 cML_o6 rIL_o6 1620 4 0 42634068 2636685076 = (42634068, 2636685076) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 246 79 79 35 325 6 = (42634068, 2636685076) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 79 + 325 = 40 + 364 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 364 = 40 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 324 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win10.lo win10.hi 1 (win10.ones 6) = true := by
  change rowCheck 3476 3542 1 ⟨181, 246, 79, 79, 35, 6, 17368⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win10.o7: S=195, D=265, w=84, t=84, u=37, g=7, A=17422
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1045, 1083, 1121, 1158, 1194, 1229, 1263, 1296, 1328, 1359, 1389, 1418, 1446, 1473, 1499, 1524, 1548, 1571, 1593, 1614, 1634, 1653, 1671, 1688, 1704, 1719, 1733, 1746, 1758, 1769, 1779, 1788, 1796, 1803, 1809, 1814, 1818, 1821, 1823]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808]
private theorem hMF_o7 : cFastB 84 84 37 349 84 84 = 1824 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1824 = 42 := by decide +kernel
private theorem hML_o7 : buildCMid 84 84 37 349 (nmin (265 + 1) 84) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1824 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 265 84 84 37 = (408576, 62431720, 22102320) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 195 84 84 37 80 186 0 = 1033161 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 195 84 84 37 80 106 1033161 = 8708155 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 195 84 84 37 80 26 8708155 = 22598880 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 195 84 84 37 26 0 22598880 = 23176275 := by decide +kernel
private theorem hTR_o7 : triRankFastB 195 265 84 84 37 = 23176275 := by
  apply triRankFastB_of_chunk
  rw [show 265 + 1 = 80 + 186 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 186 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 265 84 84 37 349 7 42 cML_o7 rIL_o7 1824 40 393 0 0 = (1430751, 15738903) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 265 84 84 37 349 7 42 cML_o7 rIL_o7 1824 40 353 1430751 15738903 = (10015441, 144423365) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 265 84 84 37 349 7 42 cML_o7 rIL_o7 1824 40 313 10015441 144423365 = (24297022, 534322465) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 265 84 84 37 349 7 42 cML_o7 rIL_o7 1824 40 273 24297022 534322465 = (36194510, 1249421138) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 265 84 84 37 349 7 42 cML_o7 rIL_o7 1824 40 233 36194510 1249421138 = (45194430, 2144422818) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 265 84 84 37 349 7 42 cML_o7 rIL_o7 1824 40 193 45194430 2144422818 = (51275950, 2988960498) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 265 84 84 37 349 7 42 cML_o7 rIL_o7 1824 40 153 51275950 2988960498 = (54451891, 3552109640) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 265 84 84 37 349 7 42 cML_o7 rIL_o7 1824 40 113 54451891 3552109640 = (55240021, 3720345897) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 265 84 84 37 349 7 42 cML_o7 rIL_o7 1824 40 73 55240021 3720345897 = (55247866, 3722305023) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 265 84 84 37 349 7 42 cML_o7 rIL_o7 1824 40 33 55247866 3722305023 = (55247866, 3722305023) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 265 84 84 37 349 7 42 cML_o7 rIL_o7 1824 33 0 55247866 3722305023 = (55247866, 3722305023) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 265 84 84 37 349 7 = (55247866, 3722305023) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 84 + 349 = 40 + 393 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 393 = 40 + 353 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 353 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win10.lo win10.hi 1 (win10.ones 7) = true := by
  change rowCheck 3476 3542 1 ⟨195, 265, 84, 84, 37, 7, 17422⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win10.o8: S=204, D=278, w=89, t=89, u=41, g=8, A=20385
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1197, 1238, 1278, 1317, 1355, 1392, 1428, 1463, 1497, 1530, 1562, 1593, 1623, 1652, 1680, 1707, 1733, 1758, 1782, 1805, 1827, 1848, 1868, 1887, 1905, 1922, 1938, 1953, 1967, 1980, 1992, 2003, 2013, 2022, 2030, 2037, 2043, 2048, 2052, 2055, 2057]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054]
private theorem hMF_o8 : cFastB 89 89 41 367 89 89 = 2058 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2058 = 45 := by decide +kernel
private theorem hML_o8 : buildCMid 89 89 41 367 (nmin (278 + 1) 89) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2058 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 278 89 89 41 = (482601, 77462434, 27761146) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 204 89 89 41 80 199 0 = 1101554 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 204 89 89 41 80 119 1101554 = 9294432 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 204 89 89 41 80 39 9294432 = 26600742 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 204 89 89 41 39 0 26600742 = 28471572 := by decide +kernel
private theorem hTR_o8 : triRankFastB 204 278 89 89 41 = 28471572 := by
  apply triRankFastB_of_chunk
  rw [show 278 + 1 = 80 + 199 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 199 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 278 89 89 41 367 8 45 cML_o8 rIL_o8 2058 40 416 0 0 = (1502151, 18024522) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 278 89 89 41 367 8 45 cML_o8 rIL_o8 2058 40 376 1502151 18024522 = (10559591, 162723392) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 278 89 89 41 367 8 45 cML_o8 rIL_o8 2058 40 336 10559591 162723392 = (27367922, 601286829) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 278 89 89 41 367 8 45 cML_o8 rIL_o8 2058 40 296 27367922 601286829 = (41935844, 1429274033) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 278 89 89 41 367 8 45 cML_o8 rIL_o8 2058 40 256 41935844 1429274033 = (53260724, 2514707493) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 278 89 89 41 367 8 45 cML_o8 rIL_o8 2058 40 216 53260724 2514707493 = (61292804, 3602257753) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 278 89 89 41 367 8 45 cML_o8 rIL_o8 2058 40 176 61292804 3602257753 = (66032709, 4428623686) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 278 89 89 41 367 8 45 cML_o8 rIL_o8 2058 40 136 66032709 4428623686 = (67745779, 4791200419) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 278 89 89 41 367 8 45 cML_o8 rIL_o8 2058 40 96 67745779 4791200419 = (67873647, 4822677545) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 278 89 89 41 367 8 45 cML_o8 rIL_o8 2058 40 56 67873647 4822677545 = (67873647, 4822677545) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 278 89 89 41 367 8 45 cML_o8 rIL_o8 2058 40 16 67873647 4822677545 = (67873647, 4822677545) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 278 89 89 41 367 8 45 cML_o8 rIL_o8 2058 16 0 67873647 4822677545 = (67873647, 4822677545) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 278 89 89 41 367 8 = (67873647, 4822677545) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 89 + 367 = 40 + 416 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 416 = 40 + 376 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 376 = 40 + 336 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 336 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win10.lo win10.hi 1 (win10.ones 8) = true := by
  change rowCheck 3476 3542 1 ⟨204, 278, 89, 89, 41, 8, 20385⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win10.o9: S=160, D=219, w=73, t=72, u=32, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 890, 921, 951, 980, 1008, 1035, 1061, 1086, 1110, 1133, 1155, 1176, 1196, 1215, 1233, 1250, 1266, 1281, 1295, 1308, 1320, 1331, 1341, 1350, 1358, 1365, 1371, 1376, 1380, 1383]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366]
private theorem hMF_o9 : cFastB 73 72 32 292 72 73 = 1385 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1385 = 37 := by decide +kernel
private theorem hML_o9 : buildCMid 73 72 32 292 (nmin (219 + 1) 72) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1385 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 219 73 72 32 = (254184, 32304678, 11914292) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 160 73 72 32 80 140 0 = 979935 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 160 73 72 32 80 60 979935 = 7760376 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 160 73 72 32 60 0 7760376 = 11625251 := by decide +kernel
private theorem hTR_o9 : triRankFastB 160 219 73 72 32 = 11625251 := by
  apply triRankFastB_of_chunk
  rw [show 219 + 1 = 80 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 140 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 219 73 72 32 292 1 37 cML_o9 rIL_o9 1385 40 325 0 0 = (1192751, 5970837) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 219 73 72 32 292 1 37 cML_o9 rIL_o9 1385 40 285 1192751 5970837 = (8046139, 69283523) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 219 73 72 32 292 1 37 cML_o9 rIL_o9 1385 40 245 8046139 69283523 = (16852979, 283328390) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 219 73 72 32 292 1 37 cML_o9 rIL_o9 1385 40 205 16852979 283328390 = (23759112, 680950914) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 219 73 72 32 292 1 37 cML_o9 rIL_o9 1385 40 165 23759112 680950914 = (28456172, 1135491774) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 219 73 72 32 292 1 37 cML_o9 rIL_o9 1385 40 125 28456172 1135491774 = (30944558, 1471622831) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 219 73 72 32 292 1 37 cML_o9 rIL_o9 1385 40 85 30944558 1471622831 = (31567968, 1577877369) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 219 73 72 32 292 1 37 cML_o9 rIL_o9 1385 40 45 31567968 1577877369 = (31573133, 1578938653) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 219 73 72 32 292 1 37 cML_o9 rIL_o9 1385 40 5 31573133 1578938653 = (31573133, 1578938653) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 219 73 72 32 292 1 37 cML_o9 rIL_o9 1385 5 0 31573133 1578938653 = (31573133, 1578938653) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 219 73 72 32 292 1 = (31573133, 1578938653) := by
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
private theorem row_o9_ok : rowCheck win10.lo win10.hi 1 (win10.ones 9) = true := by
  change rowCheck 3476 3542 1 ⟨160, 219, 73, 72, 32, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win10.h0: S=33, D=45, w=13, t=13, u=6, g=1, A=68
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 41, 46, 50, 53, 55]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem hMF_h0 : cFastB 13 13 6 58 13 13 = 56 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 56 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 13 13 6 58 (nmin (45 + 1) 13) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 56 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 45 13 13 6 = (2212, 56700, 18284) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 33 13 13 6 46 0 0 = 21952 := by decide +kernel
private theorem hTR_h0 : triRankFastB 33 45 13 13 6 = 21952 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 45 13 13 6 58 1 7 cML_h0 rIL_h0 56 40 31 0 0 = (47510, 491651) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 45 13 13 6 58 1 7 cML_h0 rIL_h0 56 31 0 47510 491651 = (51623, 623879) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 45 13 13 6 58 1 = (51623, 623879) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win10.lo win10.hi 2 (win10.h0) = true := by
  change rowCheck 3476 3542 2 ⟨33, 45, 13, 13, 6, 1, 68⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win10.h1: S=114, D=155, w=50, t=50, u=22, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 436, 457, 477, 496, 514, 531, 547, 562, 576, 589, 601, 612, 622, 631, 639, 646, 652, 657, 661, 664, 666]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664]
private theorem hMF_h1 : cFastB 50 50 22 205 50 50 = 667 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 667 = 25 := by decide +kernel
private theorem hML_h1 : buildCMid 50 50 22 205 (nmin (155 + 1) 50) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 667 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 155 50 50 22 = (87377, 7825911, 2804390) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 114 50 50 22 80 76 0 = 681139 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 114 50 50 22 76 0 681139 = 2896691 := by decide +kernel
private theorem hTR_h1 : triRankFastB 114 155 50 50 22 = 2896691 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 155 50 50 22 205 15 25 cML_h1 rIL_h1 667 40 215 0 0 = (728651, 13864009) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 155 50 50 22 205 15 25 cML_h1 rIL_h1 667 40 175 728651 13864009 = (3254530, 93329353) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 155 50 50 22 205 15 25 cML_h1 rIL_h1 667 40 135 3254530 93329353 = (4878230, 204334473) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 155 50 50 22 205 15 25 cML_h1 rIL_h1 667 40 95 4878230 204334473 = (5444715, 263957770) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 155 50 50 22 205 15 25 cML_h1 rIL_h1 667 40 55 5444715 263957770 = (5456055, 265526950) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 155 50 50 22 205 15 25 cML_h1 rIL_h1 667 40 15 5456055 265526950 = (5456055, 265526950) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 155 50 50 22 205 15 25 cML_h1 rIL_h1 667 15 0 5456055 265526950 = (5456055, 265526950) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 155 50 50 22 205 15 = (5456055, 265526950) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 50 + 205 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win10.lo win10.hi 2 (win10.h1) = true := by
  change rowCheck 3476 3542 2 ⟨114, 155, 50, 50, 22, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win10_ok : windowCheck win10 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
