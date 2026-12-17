import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win8.o0: S=104, D=141, w=45, t=45, u=20, g=0, A=21012
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543, 545]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529]
private theorem hMF_o0 : cFastB 45 45 20 186 45 45 = 546 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 546 = 23 := by decide +kernel
private theorem hML_o0 : buildCMid 45 45 20 186 (nmin (141 + 1) 45) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 546 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 141 45 45 20 = (65247, 5308576, 1885765) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 104 45 45 20 80 62 0 = 618264 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 104 45 45 20 62 0 618264 = 1986180 := by decide +kernel
private theorem hTR_o0 : triRankFastB 104 141 45 45 20 = 1986180 := by
  apply triRankFastB_of_chunk
  rw [show 141 + 1 = 80 + 62 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 141 45 45 20 186 0 23 cML_o0 rIL_o0 546 40 191 0 0 = (734601, 2957883) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 141 45 45 20 186 0 23 cML_o0 rIL_o0 546 40 151 734601 2957883 = (3006017, 34185247) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 141 45 45 20 186 0 23 cML_o0 rIL_o0 546 40 111 3006017 34185247 = (4560002, 106108582) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 141 45 45 20 186 0 23 cML_o0 rIL_o0 546 40 71 4560002 106108582 = (5243982, 163368480) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 141 45 45 20 186 0 23 cML_o0 rIL_o0 546 40 31 5243982 163368480 = (5307760, 170684992) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 141 45 45 20 186 0 23 cML_o0 rIL_o0 546 31 0 5307760 170684992 = (5307760, 170684992) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 141 45 45 20 186 0 = (5307760, 170684992) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 45 + 186 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win8.lo win8.hi 1 (win8.ones 0) = true := by
  change rowCheck 2851 3020 1 ⟨104, 141, 45, 45, 20, 0, 21012⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win8.o1: S=117, D=159, w=50, t=50, u=22, g=1, A=175405
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 436, 457, 477, 496, 514, 531, 547, 562, 576, 589, 601, 612, 622, 631, 639, 646, 652, 657, 661, 664, 666]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647]
private theorem hMF_o1 : cFastB 50 50 22 209 50 50 = 667 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 667 = 25 := by decide +kernel
private theorem hML_o1 : buildCMid 50 50 22 209 (nmin (159 + 1) 50) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 667 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 159 50 50 22 = (90045, 8246121, 2892342) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 117 50 50 22 80 80 0 = 655697 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 117 50 50 22 80 0 655697 = 3078836 := by decide +kernel
private theorem hTR_o1 : triRankFastB 117 159 50 50 22 = 3078836 := by
  apply triRankFastB_of_chunk
  rw [show 159 + 1 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 159 50 50 22 209 1 25 cML_o1 rIL_o1 667 40 219 0 0 = (835751, 4195497) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 159 50 50 22 209 1 25 cML_o1 rIL_o1 667 40 179 835751 4195497 = (3937464, 45578148) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 159 50 50 22 209 1 25 cML_o1 rIL_o1 667 40 139 3937464 45578148 = (6327435, 150268178) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 159 50 50 22 209 1 25 cML_o1 rIL_o1 667 40 99 6327435 150268178 = (7652536, 259375363) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 159 50 50 22 209 1 25 cML_o1 rIL_o1 667 40 59 7652536 259375363 = (7992986, 299199378) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 159 50 50 22 209 1 25 cML_o1 rIL_o1 667 40 19 7992986 299199378 = (7994270, 299391990) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 159 50 50 22 209 1 25 cML_o1 rIL_o1 667 19 0 7994270 299391990 = (7994270, 299391990) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 159 50 50 22 209 1 = (7994270, 299391990) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 50 + 209 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win8.lo win8.hi 1 (win8.ones 1) = true := by
  change rowCheck 2851 3020 1 ⟨117, 159, 50, 50, 22, 1, 175405⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win8.o2: S=128, D=174, w=56, t=56, u=26, g=2, A=21012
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
private theorem row_o2_ok : rowCheck win8.lo win8.hi 1 (win8.ones 2) = true := by
  change rowCheck 2851 3020 1 ⟨128, 174, 56, 56, 26, 2, 21012⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win8.o3: S=143, D=194, w=62, t=62, u=29, g=3, A=5496
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006]
private theorem hMF_o3 : cFastB 62 62 29 256 62 62 = 1020 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 62 62 29 256 (nmin (194 + 1) 62) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1020 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 194 62 62 29 = (167280, 18731705, 6699470) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 143 62 62 29 80 115 0 = 826443 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 143 62 62 29 80 35 826443 = 6067099 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 143 62 62 29 35 0 6067099 = 6976115 := by decide +kernel
private theorem hTR_o3 : triRankFastB 143 194 62 62 29 = 6976115 := by
  apply triRankFastB_of_chunk
  rw [show 194 + 1 = 80 + 115 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 115 = 80 + 35 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 194 62 62 29 256 3 31 cML_o3 rIL_o3 1020 40 278 0 0 = (1032101, 7236136) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 194 62 62 29 256 3 31 cML_o3 rIL_o3 1020 40 238 1032101 7236136 = (6218441, 72683657) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 194 62 62 29 256 3 31 cML_o3 rIL_o3 1020 40 198 6218441 72683657 = (11385945, 260811055) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 194 62 62 29 256 3 31 cML_o3 rIL_o3 1020 40 158 11385945 260811055 = (14960905, 527632735) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 194 62 62 29 256 3 31 cML_o3 rIL_o3 1020 40 118 14960905 527632735 = (16904240, 747574209) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 194 62 62 29 256 3 31 cML_o3 rIL_o3 1020 40 78 16904240 747574209 = (17396760, 820572593) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 194 62 62 29 256 3 31 cML_o3 rIL_o3 1020 40 38 17396760 820572593 = (17399872, 821139990) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 194 62 62 29 256 3 31 cML_o3 rIL_o3 1020 38 0 17399872 821139990 = (17399872, 821139990) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 194 62 62 29 256 3 = (17399872, 821139990) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 62 + 256 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win8.lo win8.hi 1 (win8.ones 3) = true := by
  change rowCheck 2851 3020 1 ⟨143, 194, 62, 62, 29, 3, 5496⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win8.o4: S=161, D=219, w=69, t=69, u=33, g=4, A=2869
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 730, 762, 793, 823, 852, 880, 907, 933, 958, 982, 1005, 1027, 1048, 1068, 1087, 1105, 1122, 1138, 1153, 1167, 1180, 1192, 1203, 1213, 1222, 1230, 1237, 1243, 1248, 1252, 1255, 1257]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230]
private theorem hMF_o4 : cFastB 69 69 33 288 69 69 = 1258 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1258 = 35 := by decide +kernel
private theorem hML_o4 : buildCMid 69 69 33 288 (nmin (219 + 1) 69) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1258 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 219 69 69 33 = (233359, 29446006, 10422717) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 161 69 69 33 80 140 0 = 867611 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 161 69 69 33 80 60 867611 = 7123187 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 161 69 69 33 60 0 7123187 = 10936795 := by decide +kernel
private theorem hTR_o4 : triRankFastB 161 219 69 69 33 = 10936795 := by
  apply triRankFastB_of_chunk
  rw [show 219 + 1 = 80 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 140 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 219 69 69 33 288 4 35 cML_o4 rIL_o4 1258 40 317 0 0 = (1174901, 9406773) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 219 69 69 33 288 4 35 cML_o4 rIL_o4 1258 40 277 1174901 9406773 = (7736414, 92239489) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 219 69 69 33 288 4 35 cML_o4 rIL_o4 1258 40 237 7736414 92239489 = (15413054, 340674965) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 219 69 69 33 288 4 35 cML_o4 rIL_o4 1258 40 197 15413054 340674965 = (21190732, 741270899) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 219 69 69 33 288 4 35 cML_o4 rIL_o4 1258 40 157 21190732 741270899 = (24955732, 1150191999) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 219 69 69 33 288 4 35 cML_o4 rIL_o4 1258 40 117 24955732 1150191999 = (26725031, 1409311120) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 219 69 69 33 288 4 35 cML_o4 rIL_o4 1258 40 77 26725031 1409311120 = (27005091, 1459758187) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 219 69 69 33 288 4 35 cML_o4 rIL_o4 1258 40 37 27005091 1459758187 = (27005091, 1459758187) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 219 69 69 33 288 4 35 cML_o4 rIL_o4 1258 37 0 27005091 1459758187 = (27005091, 1459758187) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 219 69 69 33 288 4 = (27005091, 1459758187) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 69 + 288 = 40 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 317 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win8.lo win8.hi 1 (win8.ones 4) = true := by
  change rowCheck 2851 3020 1 ⟨161, 219, 69, 69, 33, 4, 2869⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win8.o5: S=164, D=223, w=71, t=71, u=30, g=5, A=124238
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 806, 837, 867, 896, 924, 951, 977, 1002, 1026, 1049, 1071, 1092, 1112, 1131, 1149, 1166, 1182, 1197, 1211, 1224, 1236, 1247, 1257, 1266, 1274, 1281, 1287, 1292, 1296, 1299, 1301]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287]
private theorem hMF_o5 : cFastB 71 71 30 294 71 71 = 1302 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1302 = 36 := by decide +kernel
private theorem hML_o5 : buildCMid 71 71 30 294 (nmin (223 + 1) 71) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1302 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 223 71 71 30 = (245427, 31573717, 11163658) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 164 71 71 30 80 144 0 = 892242 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 164 71 71 30 80 64 892242 = 7288712 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 164 71 71 30 64 0 7288712 = 11702737 := by decide +kernel
private theorem hTR_o5 : triRankFastB 164 223 71 71 30 = 11702737 := by
  apply triRankFastB_of_chunk
  rw [show 223 + 1 = 80 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 144 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 223 71 71 30 294 5 36 cML_o5 rIL_o5 1302 40 325 0 0 = (1192751, 10741841) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 223 71 71 30 294 5 36 cML_o5 rIL_o5 1302 40 285 1192751 10741841 = (7915816, 101996245) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 223 71 71 30 294 5 36 cML_o5 rIL_o5 1302 40 245 7915816 101996245 = (15983552, 368994640) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 223 71 71 30 294 5 36 cML_o5 rIL_o5 1302 40 205 15983552 368994640 = (22093281, 796314984) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 223 71 71 30 294 5 36 cML_o5 rIL_o5 1302 40 165 22093281 796314984 = (26120001, 1236397844) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 223 71 71 30 294 5 36 cML_o5 rIL_o5 1302 40 125 26120001 1236397844 = (28075102, 1524567106) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 223 71 71 30 294 5 36 cML_o5 rIL_o5 1302 40 85 28075102 1524567106 = (28423092, 1587816864) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 223 71 71 30 294 5 36 cML_o5 rIL_o5 1302 40 45 28423092 1587816864 = (28423092, 1587816864) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 223 71 71 30 294 5 36 cML_o5 rIL_o5 1302 40 5 28423092 1587816864 = (28423092, 1587816864) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 223 71 71 30 294 5 36 cML_o5 rIL_o5 1302 5 0 28423092 1587816864 = (28423092, 1587816864) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 223 71 71 30 294 5 = (28423092, 1587816864) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 71 + 294 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 325 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win8.lo win8.hi 1 (win8.ones 5) = true := by
  change rowCheck 2851 3020 1 ⟨164, 223, 71, 71, 30, 5, 124238⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win8.o6: S=175, D=238, w=75, t=75, u=35, g=6, A=12843
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 881, 915, 948, 980, 1011, 1041, 1070, 1098, 1125, 1151, 1176, 1200, 1223, 1245, 1266, 1286, 1305, 1323, 1340, 1356, 1371, 1385, 1398, 1410, 1421, 1431, 1440, 1448, 1455, 1461, 1466, 1470, 1473, 1475]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458]
private theorem hMF_o6 : cFastB 75 75 35 313 75 75 = 1476 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1476 = 38 := by decide +kernel
private theorem hML_o6 : buildCMid 75 75 35 313 (nmin (238 + 1) 75) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1476 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 238 75 75 35 = (297414, 40785816, 14426190) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 175 75 75 35 80 159 0 = 928971 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 175 75 75 35 80 79 928971 = 7782371 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 175 75 75 35 79 0 7782371 = 15147365 := by decide +kernel
private theorem hTR_o6 : triRankFastB 175 238 75 75 35 = 15147365 := by
  apply triRankFastB_of_chunk
  rw [show 238 + 1 = 80 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 159 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 238 75 75 35 313 6 38 cML_o6 rIL_o6 1476 40 348 0 0 = (1276051, 12765338) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 238 75 75 35 313 6 38 cML_o6 rIL_o6 1476 40 308 1276051 12765338 = (8767141, 118757344) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 238 75 75 35 313 6 38 cML_o6 rIL_o6 1476 40 268 8767141 118757344 = (18791905, 432913136) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 238 75 75 35 313 6 38 cML_o6 rIL_o6 1476 40 228 18791905 432913136 = (26647777, 961851586) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 238 75 75 35 313 6 38 cML_o6 rIL_o6 1476 40 188 26647777 961851586 = (32143497, 1548876106) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 238 75 75 35 313 6 38 cML_o6 rIL_o6 1476 40 148 32143497 1548876106 = (35277873, 2005274813) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 238 75 75 35 313 6 38 cML_o6 rIL_o6 1476 40 108 35277873 2005274813 = (36258503, 2183793432) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 238 75 75 35 313 6 38 cML_o6 rIL_o6 1476 40 68 36258503 2183793432 = (36291365, 2190884234) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 238 75 75 35 313 6 38 cML_o6 rIL_o6 1476 40 28 36291365 2190884234 = (36291365, 2190884234) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 238 75 75 35 313 6 38 cML_o6 rIL_o6 1476 28 0 36291365 2190884234 = (36291365, 2190884234) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 238 75 75 35 313 6 = (36291365, 2190884234) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 75 + 313 = 40 + 348 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 348 = 40 + 308 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 308 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win8.lo win8.hi 1 (win8.ones 6) = true := by
  change rowCheck 2851 3020 1 ⟨175, 238, 75, 75, 35, 6, 12843⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win8.o7: S=193, D=264, w=80, t=80, u=40, g=7, A=18947
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 901, 940, 978, 1015, 1051, 1086, 1120, 1153, 1185, 1216, 1246, 1275, 1303, 1330, 1356, 1381, 1405, 1428, 1450, 1471, 1491, 1510, 1528, 1545, 1561, 1576, 1590, 1603, 1615, 1626, 1636, 1645, 1653, 1660, 1666, 1671, 1675, 1678, 1680]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680]
private theorem hMF_o7 : cFastB 80 80 40 344 80 80 = 1681 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1681 = 41 := by decide +kernel
private theorem hML_o7 : buildCMid 80 80 40 344 (nmin (264 + 1) 80) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1681 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 264 80 80 40 = (378225, 57254860, 19639820) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 193 80 80 40 80 185 0 = 847607 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 193 80 80 40 80 105 847607 = 7759337 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 193 80 80 40 80 25 7759337 = 20703867 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 193 80 80 40 25 0 20703867 = 21215742 := by decide +kernel
private theorem hTR_o7 : triRankFastB 193 264 80 80 40 = 21215742 := by
  apply triRankFastB_of_chunk
  rw [show 264 + 1 = 80 + 185 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 185 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 264 80 80 40 344 7 41 cML_o7 rIL_o7 1681 40 384 0 0 = (1424801, 15673614) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 264 80 80 40 344 7 41 cML_o7 rIL_o7 1681 40 344 1424801 15673614 = (9973291, 143780244) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 264 80 80 40 344 7 41 cML_o7 rIL_o7 1681 40 304 9973291 143780244 = (23117721, 529221782) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 264 80 80 40 344 7 41 cML_o7 rIL_o7 1681 40 264 23117721 529221782 = (33882287, 1218269180) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 264 80 80 40 344 7 41 cML_o7 rIL_o7 1681 40 224 33882287 1218269180 = (41964187, 2055279060) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 264 80 80 40 344 7 41 cML_o7 rIL_o7 1681 40 184 41964187 2055279060 = (47356487, 2826096940) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 264 80 80 40 344 7 41 cML_o7 rIL_o7 1681 40 144 47356487 2826096940 = (50074297, 3318617038) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 264 80 80 40 344 7 41 cML_o7 rIL_o7 1681 40 104 50074297 3318617038 = (50661837, 3445919778) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 264 80 80 40 344 7 41 cML_o7 rIL_o7 1681 40 64 50661837 3445919778 = (50663304, 3446292925) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 264 80 80 40 344 7 41 cML_o7 rIL_o7 1681 40 24 50663304 3446292925 = (50663304, 3446292925) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 264 80 80 40 344 7 41 cML_o7 rIL_o7 1681 24 0 50663304 3446292925 = (50663304, 3446292925) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 264 80 80 40 344 7 = (50663304, 3446292925) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 80 + 344 = 40 + 384 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 384 = 40 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 344 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win8.lo win8.hi 1 (win8.ones 7) = true := by
  change rowCheck 2851 3020 1 ⟨193, 264, 80, 80, 40, 7, 18947⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win8.o8: S=203, D=276, w=87, t=87, u=35, g=8, A=56796
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1026, 1062, 1098, 1134, 1170, 1206, 1242, 1278, 1313, 1347, 1380, 1412, 1443, 1473, 1502, 1530, 1557, 1583, 1608, 1632, 1655, 1677, 1698, 1718, 1737, 1755, 1772, 1788, 1803, 1817, 1830, 1842, 1853, 1863, 1872, 1880, 1887, 1893, 1898, 1902, 1905, 1907]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872]
private theorem hMF_o8 : cFastB 87 87 35 363 87 87 = 1908 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1908 = 43 := by decide +kernel
private theorem hML_o8 : buildCMid 87 87 35 363 (nmin (276 + 1) 87) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1908 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 276 87 87 35 = (445518, 70845312, 24709926) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 203 87 87 35 80 197 0 = 1021859 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 203 87 87 35 80 117 1021859 = 8713752 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 203 87 87 35 80 37 8713752 = 24715977 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 203 87 87 35 37 0 24715977 = 26324274 := by decide +kernel
private theorem hTR_o8 : triRankFastB 203 276 87 87 35 = 26324274 := by
  apply triRankFastB_of_chunk
  rw [show 276 + 1 = 80 + 197 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 197 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 276 87 87 35 363 8 43 cML_o8 rIL_o8 1908 40 410 0 0 = (1490251, 17882044) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 276 87 87 35 363 8 43 cML_o8 rIL_o8 1908 40 370 1490251 17882044 = (10452701, 161332823) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 276 87 87 35 363 8 43 cML_o8 rIL_o8 1908 40 330 10452701 161332823 = (25980985, 591272892) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 276 87 87 35 363 8 43 cML_o8 rIL_o8 1908 40 290 25980985 591272892 = (39190098, 1380398739) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 276 87 87 35 363 8 43 cML_o8 rIL_o8 1908 40 250 39190098 1380398739 = (49375698, 2389011579) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 276 87 87 35 363 8 43 cML_o8 rIL_o8 1908 40 210 49375698 2389011579 = (56508498, 3377531619) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 276 87 87 35 363 8 43 cML_o8 rIL_o8 1908 40 170 56508498 3377531619 = (60589789, 4101991772) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 276 87 87 35 363 8 43 cML_o8 rIL_o8 1908 40 130 60589789 4101991772 = (61923679, 4388444980) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 276 87 87 35 363 8 43 cML_o8 rIL_o8 1908 40 90 61923679 4388444980 = (61987074, 4404261165) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 276 87 87 35 363 8 43 cML_o8 rIL_o8 1908 40 50 61987074 4404261165 = (61987074, 4404261165) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 276 87 87 35 363 8 43 cML_o8 rIL_o8 1908 40 10 61987074 4404261165 = (61987074, 4404261165) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 276 87 87 35 363 8 43 cML_o8 rIL_o8 1908 10 0 61987074 4404261165 = (61987074, 4404261165) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 276 87 87 35 363 8 = (61987074, 4404261165) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 87 + 363 = 40 + 410 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 410 = 40 + 370 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 370 = 40 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 330 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win8.lo win8.hi 1 (win8.ones 8) = true := by
  change rowCheck 2851 3020 1 ⟨203, 276, 87, 87, 35, 8, 56796⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win8.o9: S=157, D=213, w=69, t=69, u=32, g=1, A=637
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251, 1253]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222]
private theorem hMF_o9 : cFastB 69 69 32 282 69 69 = 1254 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1254 = 35 := by decide +kernel
private theorem hML_o9 : buildCMid 69 69 32 282 (nmin (213 + 1) 69) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1254 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 213 69 69 32 = (225093, 27723014, 10028579) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 157 69 69 32 80 134 0 = 933093 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 157 69 69 32 80 54 933093 = 7305804 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 157 69 69 32 54 0 7305804 = 10275011 := by decide +kernel
private theorem hTR_o9 : triRankFastB 157 213 69 69 32 = 10275011 := by
  apply triRankFastB_of_chunk
  rw [show 213 + 1 = 80 + 134 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 134 = 80 + 54 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 40 311 0 0 = (1157051, 5793303) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 40 271 1157051 5793303 = (7604572, 66964107) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 40 231 7604572 66964107 = (15249720, 270675281) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 40 191 15249720 270675281 = (21086129, 630989564) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 40 151 21086129 630989564 = (24917609, 1017773824) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 40 111 24917609 1017773824 = (26760630, 1273573450) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 40 71 26760630 1273573450 = (27083320, 1329279708) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 40 31 27083320 1329279708 = (27083320, 1329279708) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 31 0 27083320 1329279708 = (27083320, 1329279708) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 213 69 69 32 282 1 = (27083320, 1329279708) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 69 + 282 = 40 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 311 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win8.lo win8.hi 1 (win8.ones 9) = true := by
  change rowCheck 2851 3020 1 ⟨157, 213, 69, 69, 32, 1, 637⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win8.h0: S=39, D=53, w=16, t=16, u=7, g=1, A=70
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 59, 65, 70, 74, 77, 79]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem hMF_h0 : cFastB 16 16 7 69 16 16 = 80 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 80 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 16 16 7 69 (nmin (53 + 1) 16) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 80 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 53 16 16 7 = (3680, 111700, 37376) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 39 16 16 7 54 0 0 = 42883 := by decide +kernel
private theorem hTR_h0 : triRankFastB 39 53 16 16 7 = 42883 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 53 16 16 7 69 1 8 cML_h0 rIL_h0 80 40 45 0 0 = (83691, 804213) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 53 16 16 7 69 1 8 cML_h0 rIL_h0 80 40 5 83691 804213 = (102851, 1417587) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 53 16 16 7 69 1 8 cML_h0 rIL_h0 80 5 0 102851 1417587 = (102851, 1417587) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 53 16 16 7 69 1 = (102851, 1417587) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 16 + 69 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win8.lo win8.hi 2 (win8.h0) = true := by
  change rowCheck 2851 3020 2 ⟨39, 53, 16, 16, 7, 1, 70⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win8.h1: S=99, D=135, w=43, t=43, u=19, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 329, 347, 364, 380, 395, 409, 422, 434, 445, 455, 464, 472, 479, 485, 490, 494, 497, 499]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495]
private theorem hMF_h1 : cFastB 43 43 19 178 43 43 = 500 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 500 = 22 := by decide +kernel
private theorem hML_h1 : buildCMid 43 43 19 178 (nmin (135 + 1) 43) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 500 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 135 43 43 19 = (57250, 4458500, 1579840) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 99 43 43 19 80 56 0 = 578134 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 99 43 43 19 56 0 578134 = 1647384 := by decide +kernel
private theorem hTR_h1 : triRankFastB 99 135 43 43 19 = 1647384 := by
  apply triRankFastB_of_chunk
  rw [show 135 + 1 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 135 43 43 19 178 12 22 cML_h1 rIL_h1 500 40 181 0 0 = (627501, 10062393) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 135 43 43 19 178 12 22 cML_h1 rIL_h1 500 40 141 627501 10062393 = (2236706, 62079749) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 135 43 43 19 178 12 22 cML_h1 rIL_h1 500 40 101 2236706 62079749 = (3062546, 120221589) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 135 43 43 19 178 12 22 cML_h1 rIL_h1 500 40 61 3062546 120221589 = (3188363, 133194648) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 135 43 43 19 178 12 22 cML_h1 rIL_h1 500 40 21 3188363 133194648 = (3188363, 133194648) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 135 43 43 19 178 12 22 cML_h1 rIL_h1 500 21 0 3188363 133194648 = (3188363, 133194648) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 135 43 43 19 178 12 = (3188363, 133194648) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 43 + 178 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win8.lo win8.hi 2 (win8.h1) = true := by
  change rowCheck 2851 3020 2 ⟨99, 135, 43, 43, 19, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win8_ok : windowCheck win8 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
