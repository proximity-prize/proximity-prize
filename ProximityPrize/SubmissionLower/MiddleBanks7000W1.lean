import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win1.o0: S=113, D=154, w=49, t=49, u=22, g=0, A=29041
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 413, 434, 454, 473, 491, 508, 524, 539, 553, 566, 578, 589, 599, 608, 616, 623, 629, 634, 638, 641, 643]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600, 625]
private theorem hMF_o0 : cFastB 49 49 22 203 49 49 = 644 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 644 = 25 := by decide +kernel
private theorem hML_o0 : buildCMid 49 49 22 203 (nmin (154 + 1) 49) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 644 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 154 49 49 22 = (84042, 7465570, 2649002) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 113 49 49 22 80 75 0 = 650884 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 113 49 49 22 75 0 650884 = 2759665 := by decide +kernel
private theorem hTR_o0 : triRankFastB 113 154 49 49 22 = 2759665 := by
  apply triRankFastB_of_chunk
  rw [show 154 + 1 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 154 49 49 22 203 0 25 cML_o0 rIL_o0 644 40 212 0 0 = (811951, 3265190) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 154 49 49 22 203 0 25 cML_o0 rIL_o0 644 40 172 811951 3265190 = (3745393, 38952240) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 154 49 49 22 203 0 25 cML_o0 rIL_o0 644 40 132 3745393 38952240 = (5979868, 132976098) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 154 49 49 22 203 0 25 cML_o0 rIL_o0 644 40 92 5979868 132976098 = (7186674, 230061522) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 154 49 49 22 203 0 25 cML_o0 rIL_o0 644 40 52 7186674 230061522 = (7464464, 261857759) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 154 49 49 22 203 0 25 cML_o0 rIL_o0 644 40 12 7464464 261857759 = (7464677, 261889448) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 154 49 49 22 203 0 25 cML_o0 rIL_o0 644 12 0 7464677 261889448 = (7464677, 261889448) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 154 49 49 22 203 0 = (7464677, 261889448) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 49 + 203 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  exact hPK_o0_6
private theorem row_o0_ok : rowCheck win1.lo win1.hi 1 (win1.ones 0) = true := by
  change rowCheck 1201 1275 1 ⟨113, 154, 49, 49, 22, 0, 29041⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win1.o1: S=119, D=161, w=52, t=52, u=24, g=1, A=30861
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o1 : cFastB 52 52 24 213 52 52 = 725 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 52 52 24 213 (nmin (161 + 1) 52) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 725 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 161 52 52 24 = (98600, 9174875, 3304750) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 119 52 52 24 80 82 0 = 728239 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 119 52 52 24 80 2 728239 = 3432296 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 119 52 52 24 2 0 3432296 = 3432769 := by decide +kernel
private theorem hTR_o1 : triRankFastB 119 161 52 52 24 = 3432769 := by
  apply triRankFastB_of_chunk
  rw [show 161 + 1 = 80 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 82 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 161 52 52 24 213 1 26 cML_o1 rIL_o1 725 40 225 0 0 = (847651, 4254675) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 161 52 52 24 213 1 26 cML_o1 rIL_o1 725 40 185 847651 4254675 = (4209044, 46583796) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 161 52 52 24 213 1 26 cML_o1 rIL_o1 725 40 145 4209044 46583796 = (6904433, 158467355) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 161 52 52 24 213 1 26 cML_o1 rIL_o1 725 40 105 6904433 158467355 = (8444933, 281758855) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 161 52 52 24 213 1 26 cML_o1 rIL_o1 725 40 65 8444933 281758855 = (8894043, 333556940) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 161 52 52 24 213 1 26 cML_o1 rIL_o1 725 40 25 8894043 333556940 = (8899633, 334380771) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 161 52 52 24 213 1 26 cML_o1 rIL_o1 725 25 0 8899633 334380771 = (8899633, 334380771) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 161 52 52 24 213 1 = (8899633, 334380771) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 52 + 213 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win1.lo win1.hi 1 (win1.ones 1) = true := by
  change rowCheck 1201 1275 1 ⟨119, 161, 52, 52, 24, 1, 30861⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win1.o2: S=125, D=170, w=54, t=53, u=25, g=2, A=17161
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775]
private theorem hMF_o2 : cFastB 54 53 25 224 53 54 = 779 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 779 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 54 53 25 224 (nmin (170 + 1) 53) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 779 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 170 54 53 25 = (112203, 10999261, 3906812) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 125 54 53 25 80 91 0 = 714020 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 125 54 53 25 80 11 714020 = 4052215 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 125 54 53 25 11 0 4052215 = 4085820 := by decide +kernel
private theorem hTR_o2 : triRankFastB 125 170 54 53 25 = 4085820 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 170 54 53 25 224 2 27 cML_o2 rIL_o2 779 40 238 0 0 = (895251, 5386638) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 170 54 53 25 224 2 27 cML_o2 rIL_o2 779 40 198 895251 5386638 = (4650122, 55514814) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 170 54 53 25 224 2 27 cML_o2 rIL_o2 779 40 158 4650122 55514814 = (7785277, 187233858) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 170 54 53 25 224 2 27 cML_o2 rIL_o2 779 40 118 7785277 187233858 = (9680457, 340259178) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 170 54 53 25 224 2 27 cML_o2 rIL_o2 779 40 78 9680457 340259178 = (10363308, 420271526) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 170 54 53 25 224 2 27 cML_o2 rIL_o2 779 40 38 10363308 420271526 = (10393303, 424726497) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 170 54 53 25 224 2 27 cML_o2 rIL_o2 779 38 0 10393303 424726497 = (10393303, 424726497) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 170 54 53 25 224 2 = (10393303, 424726497) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 54 + 224 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win1.lo win1.hi 1 (win1.ones 2) = true := by
  change rowCheck 1201 1275 1 ⟨125, 170, 54, 53, 25, 2, 17161⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win1.o3: S=134, D=182, w=58, t=56, u=25, g=3, A=5632
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 584, 608, 631, 653, 674, 694, 713, 731, 748, 764, 779, 793, 806, 818, 829, 839, 848, 856, 863, 869, 874, 878]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852]
private theorem hMF_o3 : cFastB 58 56 25 240 56 58 = 881 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 881 = 29 := by decide +kernel
private theorem hML_o3 : buildCMid 58 56 25 240 (nmin (182 + 1) 56) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 881 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 182 58 56 25 = (135759, 14249829, 5042644) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 134 58 56 25 80 103 0 = 756150 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 134 58 56 25 80 23 756150 = 5035944 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 134 58 56 25 23 0 5035944 = 5306194 := by decide +kernel
private theorem hTR_o3 : triRankFastB 134 182 58 56 25 = 5306194 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 182 58 56 25 240 3 29 cML_o3 rIL_o3 881 40 258 0 0 = (960701, 6738268) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 182 58 56 25 240 3 29 cML_o3 rIL_o3 881 40 218 960701 6738268 = (5353794, 66724570) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 182 58 56 25 240 3 29 cML_o3 rIL_o3 881 40 178 5353794 66724570 = (9310782, 227511756) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 182 58 56 25 240 3 29 cML_o3 rIL_o3 881 40 138 9310782 227511756 = (11872082, 430831596) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 182 58 56 25 240 3 29 cML_o3 rIL_o3 881 40 98 11872082 430831596 = (13032061, 566614547) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 182 58 56 25 240 3 29 cML_o3 rIL_o3 881 40 58 13032061 566614547 = (13173485, 587757792) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 182 58 56 25 240 3 29 cML_o3 rIL_o3 881 40 18 13173485 587757792 = (13173485, 587757792) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 182 58 56 25 240 3 29 cML_o3 rIL_o3 881 18 0 13173485 587757792 = (13173485, 587757792) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 182 58 56 25 240 3 = (13173485, 587757792) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 58 + 240 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win1.lo win1.hi 1 (win1.ones 3) = true := by
  change rowCheck 1201 1275 1 ⟨134, 182, 58, 56, 25, 3, 5632⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win1.o4: S=137, D=185, w=60, t=60, u=28, g=4, A=4384
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931]
private theorem hMF_o4 : cFastB 60 60 28 245 60 60 = 957 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem hML_o4 : buildCMid 60 60 28 245 (nmin (185 + 1) 60) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 957 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 185 60 60 28 = (149292, 15972011, 5781730) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 137 60 60 28 80 106 0 = 844918 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 137 60 60 28 80 26 844918 = 5601219 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 137 60 60 28 26 0 5601219 = 5988606 := by decide +kernel
private theorem hTR_o4 : triRankFastB 137 185 60 60 28 = 5988606 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 185 60 60 28 245 4 30 cML_o4 rIL_o4 957 40 265 0 0 = (972601, 7793847) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 185 60 60 28 245 4 30 cML_o4 rIL_o4 957 40 225 972601 7793847 = (5652062, 74316329) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 185 60 60 28 245 4 30 cML_o4 rIL_o4 957 40 185 5652062 74316329 = (10034316, 251383355) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 185 60 60 28 245 4 30 cML_o4 rIL_o4 957 40 145 10034316 251383355 = (12904336, 478307215) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 185 60 60 28 245 4 30 cML_o4 rIL_o4 957 40 105 12904336 478307215 = (14249481, 635600647) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 185 60 60 28 245 4 30 cML_o4 rIL_o4 957 40 65 14249481 635600647 = (14440102, 664164461) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 185 60 60 28 245 4 30 cML_o4 rIL_o4 957 40 25 14440102 664164461 = (14440102, 664164461) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 185 60 60 28 245 4 30 cML_o4 rIL_o4 957 25 0 14440102 664164461 = (14440102, 664164461) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 185 60 60 28 245 4 = (14440102, 664164461) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 60 + 245 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win1.lo win1.hi 1 (win1.ones 4) = true := by
  change rowCheck 1201 1275 1 ⟨137, 185, 60, 60, 28, 4, 4384⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win1.o5: S=141, D=192, w=62, t=61, u=28, g=5, A=4494
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011]
private theorem hMF_o5 : cFastB 62 61 28 254 61 62 = 1014 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1014 = 31 := by decide +kernel
private theorem hML_o5 : buildCMid 62 61 28 254 (nmin (192 + 1) 61) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1014 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 192 62 61 28 = (164299, 18230018, 6558928) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 141 62 61 28 80 113 0 = 820850 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 141 62 61 28 80 33 820850 = 5948221 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 141 62 61 28 33 0 5948221 = 6711791 := by decide +kernel
private theorem hTR_o5 : triRankFastB 141 192 62 61 28 = 6711791 := by
  apply triRankFastB_of_chunk
  rw [show 192 + 1 = 80 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 113 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 192 62 61 28 254 5 31 cML_o5 rIL_o5 1014 40 276 0 0 = (1008301, 9086782) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 192 62 61 28 254 5 31 cML_o5 rIL_o5 1014 40 236 1008301 9086782 = (6030381, 84231002) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 192 62 61 28 254 5 31 cML_o5 rIL_o5 1014 40 196 6030381 84231002 = (10911997, 282735665) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 192 62 61 28 254 5 31 cML_o5 rIL_o5 1014 40 156 10911997 282735665 = (14193917, 543143045) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 192 62 61 28 254 5 31 cML_o5 rIL_o5 1014 40 116 14193917 543143045 = (15855096, 738562422) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 192 62 61 28 254 5 31 cML_o5 rIL_o5 1014 40 76 15855096 738562422 = (16171836, 786608939) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 192 62 61 28 254 5 31 cML_o5 rIL_o5 1014 40 36 16171836 786608939 = (16171839, 786609513) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 192 62 61 28 254 5 31 cML_o5 rIL_o5 1014 36 0 16171839 786609513 = (16171839, 786609513) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 192 62 61 28 254 5 = (16171839, 786609513) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 62 + 254 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win1.lo win1.hi 1 (win1.ones 5) = true := by
  change rowCheck 1201 1275 1 ⟨141, 192, 62, 61, 28, 5, 4494⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win1.o6: S=144, D=196, w=62, t=62, u=29, g=6, A=24737
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993]
private theorem hMF_o6 : cFastB 62 62 29 258 62 62 = 1020 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem hML_o6 : buildCMid 62 62 29 258 (nmin (196 + 1) 62) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1020 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 196 62 62 29 = (169320, 19130525, 6783300) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 144 62 62 29 80 117 0 = 795399 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 144 62 62 29 80 37 795399 = 6032489 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 144 62 62 29 37 0 6032489 = 7091469 := by decide +kernel
private theorem hTR_o6 : triRankFastB 144 196 62 62 29 = 7091469 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 196 62 62 29 258 6 31 cML_o6 rIL_o6 1020 40 280 0 0 = (1026151, 10273100) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 196 62 62 29 258 6 31 cML_o6 rIL_o6 1020 40 240 1026151 10273100 = (6162594, 92753710) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 196 62 62 29 258 6 31 cML_o6 rIL_o6 1020 40 200 6162594 92753710 = (11160309, 305212142) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 196 62 62 29 258 6 31 cML_o6 rIL_o6 1020 40 160 11160309 305212142 = (14543749, 580604542) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 196 62 62 29 258 6 31 cML_o6 rIL_o6 1020 40 120 14543749 580604542 = (16295809, 790568340) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 196 62 62 29 258 6 31 cML_o6 rIL_o6 1020 40 80 16295809 790568340 = (16656259, 846169042) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 196 62 62 29 258 6 31 cML_o6 rIL_o6 1020 40 40 16656259 846169042 = (16656372, 846190698) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 196 62 62 29 258 6 31 cML_o6 rIL_o6 1020 40 0 16656372 846190698 = (16656372, 846190698) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 196 62 62 29 258 6 = (16656372, 846190698) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 62 + 258 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win1.lo win1.hi 1 (win1.ones 6) = true := by
  change rowCheck 1201 1275 1 ⟨144, 196, 62, 62, 29, 6, 24737⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win1.o7: S=150, D=204, w=65, t=64, u=30, g=7, A=5879
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106]
private theorem hMF_o7 : cFastB 65 64 30 269 64 65 = 1115 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1115 = 33 := by decide +kernel
private theorem hML_o7 : buildCMid 65 64 30 269 (nmin (204 + 1) 64) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1115 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 204 65 64 30 = (192370, 22640620, 8069810) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 150 65 64 30 80 125 0 = 841191 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 150 65 64 30 80 45 841191 = 6572212 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 150 65 64 30 45 0 6572212 = 8390367 := by decide +kernel
private theorem hTR_o7 : triRankFastB 150 204 65 64 30 = 8390367 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 204 65 64 30 269 7 33 cML_o7 rIL_o7 1115 40 294 0 0 = (1067801, 11756274) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 204 65 64 30 269 7 33 cML_o7 rIL_o7 1115 40 254 1067801 11756274 = (6674980, 104414185) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 204 65 64 30 269 7 33 cML_o7 rIL_o7 1115 40 214 6674980 104414185 = (12477489, 345561632) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 204 65 64 30 269 7 33 cML_o7 rIL_o7 1115 40 174 12477489 345561632 = (16523309, 670496012) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 204 65 64 30 269 7 33 cML_o7 rIL_o7 1115 40 134 16523309 670496012 = (18785134, 939944702) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 204 65 64 30 269 7 33 cML_o7 rIL_o7 1115 40 94 18785134 939944702 = (19410579, 1036843369) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 204 65 64 30 269 7 33 cML_o7 rIL_o7 1115 40 54 19410579 1036843369 = (19418453, 1038330651) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 204 65 64 30 269 7 33 cML_o7 rIL_o7 1115 40 14 19418453 1038330651 = (19418453, 1038330651) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 204 65 64 30 269 7 33 cML_o7 rIL_o7 1115 14 0 19418453 1038330651 = (19418453, 1038330651) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 204 65 64 30 269 7 = (19418453, 1038330651) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 65 + 269 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win1.lo win1.hi 1 (win1.ones 7) = true := by
  change rowCheck 1201 1275 1 ⟨150, 204, 65, 64, 30, 7, 5879⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win1.o8: S=152, D=207, w=66, t=66, u=30, g=8, A=47597
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 712, 741, 769, 796, 822, 847, 871, 894, 916, 937, 957, 976, 994, 1011, 1027, 1042, 1056, 1069, 1081, 1092, 1102, 1111, 1119, 1126, 1132, 1137, 1141, 1144, 1146]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117]
private theorem hMF_o8 : cFastB 66 66 30 273 66 66 = 1147 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1147 = 33 := by decide +kernel
private theorem hML_o8 : buildCMid 66 66 30 273 (nmin (207 + 1) 66) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1147 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 207 66 66 30 = (200725, 23975741, 8544282) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 152 66 66 30 80 128 0 = 846136 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 152 66 66 30 80 48 846136 = 6700256 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 152 66 66 30 48 0 6700256 = 8852190 := by decide +kernel
private theorem hTR_o8 : triRankFastB 152 207 66 66 30 = 8852190 := by
  apply triRankFastB_of_chunk
  rw [show 207 + 1 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 207 66 66 30 273 8 33 cML_o8 rIL_o8 1147 40 299 0 0 = (1079701, 12966553) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 207 66 66 30 273 8 33 cML_o8 rIL_o8 1147 40 259 1079701 12966553 = (6823941, 113054504) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 207 66 66 30 273 8 33 cML_o8 rIL_o8 1147 40 219 6823941 113054504 = (12869460, 369421870) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 207 66 66 30 273 8 33 cML_o8 rIL_o8 1147 40 179 12869460 369421870 = (17106720, 713591430) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 207 66 66 30 273 8 33 cML_o8 rIL_o8 1147 40 139 17106720 713591430 = (19508780, 1002173790) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 207 66 66 30 273 8 33 cML_o8 rIL_o8 1147 40 99 19508780 1002173790 = (20205874, 1111097820) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 207 66 66 30 273 8 33 cML_o8 rIL_o8 1147 40 59 20205874 1111097820 = (20217804, 1113365426) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 207 66 66 30 273 8 33 cML_o8 rIL_o8 1147 40 19 20217804 1113365426 = (20217804, 1113365426) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 207 66 66 30 273 8 33 cML_o8 rIL_o8 1147 19 0 20217804 1113365426 = (20217804, 1113365426) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 207 66 66 30 273 8 = (20217804, 1113365426) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 66 + 273 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win1.lo win1.hi 1 (win1.ones 8) = true := by
  change rowCheck 1201 1275 1 ⟨152, 207, 66, 66, 30, 8, 47597⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win1.o9: S=133, D=181, w=58, t=57, u=25, g=1, A=697
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 584, 608, 631, 653, 674, 694, 713, 731, 748, 764, 779, 793, 806, 818, 829, 839, 848, 856, 863, 869, 874, 878, 881]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867]
private theorem hMF_o9 : cFastB 58 57 25 239 57 58 = 883 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 883 = 29 := by decide +kernel
private theorem hML_o9 : buildCMid 58 57 25 239 (nmin (181 + 1) 57) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 883 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 181 58 57 25 = (135128, 14119237, 5023431) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 133 58 57 25 80 102 0 = 758825 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 133 58 57 25 80 22 758825 = 4983827 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 133 58 57 25 22 0 4983827 = 5221141 := by decide +kernel
private theorem hTR_o9 : triRankFastB 133 181 58 57 25 = 5221141 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 181 58 57 25 239 1 29 cML_o9 rIL_o9 883 40 257 0 0 = (966651, 4846455) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 181 58 57 25 239 1 29 cML_o9 rIL_o9 883 40 217 966651 4846455 = (5412541, 54496293) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 181 58 57 25 239 1 29 cML_o9 rIL_o9 883 40 177 5412541 54496293 = (9511153, 201667152) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 181 58 57 25 239 1 29 cML_o9 rIL_o9 883 40 137 9511153 201667152 = (12224573, 403018292) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 181 58 57 25 239 1 29 cML_o9 rIL_o9 883 40 97 12224573 403018292 = (13530348, 549424595) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 181 58 57 25 239 1 29 cML_o9 rIL_o9 883 40 57 13530348 549424595 = (13735173, 579140489) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 181 58 57 25 239 1 29 cML_o9 rIL_o9 883 40 17 13735173 579140489 = (13735173, 579140489) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 181 58 57 25 239 1 29 cML_o9 rIL_o9 883 17 0 13735173 579140489 = (13735173, 579140489) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 181 58 57 25 239 1 = (13735173, 579140489) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 58 + 239 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win1.lo win1.hi 1 (win1.ones 9) = true := by
  change rowCheck 1201 1275 1 ⟨133, 181, 58, 57, 25, 1, 697⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win1.h0: S=70, D=95, w=30, t=30, u=14, g=1, A=85
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 164, 177, 189, 200, 210, 219, 227, 234, 240, 245, 249, 252, 254]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem hMF_h0 : cFastB 30 30 14 125 30 30 = 255 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 255 = 15 := by decide +kernel
private theorem hML_h0 : buildCMid 30 30 14 125 (nmin (95 + 1) 30) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 255 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 95 30 30 14 = (20655, 1130585, 398170) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 70 30 30 14 80 16 0 = 377314 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 70 30 30 14 16 0 377314 = 425199 := by decide +kernel
private theorem hTR_h0 : triRankFastB 70 95 30 30 14 = 425199 := by
  apply triRankFastB_of_chunk
  rw [show 95 + 1 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 95 30 30 14 125 1 15 cML_h0 rIL_h0 255 40 115 0 0 = (398441, 2282344) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 95 30 30 14 125 1 15 cML_h0 rIL_h0 255 40 75 398441 2282344 = (933140, 16235746) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 95 30 30 14 125 1 15 cML_h0 rIL_h0 255 40 35 933140 16235746 = (1075811, 24785911) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 95 30 30 14 125 1 15 cML_h0 rIL_h0 255 35 0 1075811 24785911 = (1075886, 24792771) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 95 30 30 14 125 1 = (1075886, 24792771) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 30 + 125 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win1.lo win1.hi 2 (win1.h0) = true := by
  change rowCheck 1201 1275 2 ⟨70, 95, 30, 30, 14, 1, 85⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win1.h1: S=145, D=197, w=64, t=64, u=29, g=20, A=167
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 674, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814, 852, 891, 930, 970, 1010, 1051]
private theorem hMF_h1 : cFastB 64 64 29 261 64 64 = 1080 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem hML_h1 : buildCMid 64 64 29 261 (nmin (197 + 1) 64) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 20 1080 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 197 64 64 29 = (179280, 20428830, 7392890) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 145 64 64 29 80 118 0 = 866779 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 145 64 64 29 80 38 866779 = 6399053 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 145 64 64 29 38 0 6399053 = 7543880 := by decide +kernel
private theorem hTR_h1 : triRankFastB 145 197 64 64 29 = 7543880 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 197 64 64 29 261 20 32 cML_h1 rIL_h1 1080 40 285 0 0 = (948801, 22784907) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 197 64 64 29 261 20 32 cML_h1 rIL_h1 1080 40 245 948801 22784907 = (5737644, 170224896) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 197 64 64 29 261 20 32 cML_h1 rIL_h1 1080 40 205 5737644 170224896 = (10203569, 445923323) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 197 64 64 29 261 20 32 cML_h1 rIL_h1 1080 40 165 10203569 445923323 = (12941529, 722927323) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 197 64 64 29 261 20 32 cML_h1 rIL_h1 1080 40 125 12941529 722927323 = (13968978, 865645895) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 197 64 64 29 261 20 32 cML_h1 rIL_h1 1080 40 85 13968978 865645895 = (14011506, 873010680) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 197 64 64 29 261 20 32 cML_h1 rIL_h1 1080 40 45 14011506 873010680 = (14011506, 873010680) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 197 64 64 29 261 20 32 cML_h1 rIL_h1 1080 40 5 14011506 873010680 = (14011506, 873010680) := by decide +kernel
private theorem hPK_h1_8 : pluckerChunk 197 64 64 29 261 20 32 cML_h1 rIL_h1 1080 5 0 14011506 873010680 = (14011506, 873010680) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 197 64 64 29 261 20 = (14011506, 873010680) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 64 + 261 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_7]
  exact hPK_h1_8
private theorem row_h1_ok : rowCheck win1.lo win1.hi 2 (win1.h1) = true := by
  change rowCheck 1201 1275 2 ⟨145, 197, 64, 64, 29, 20, 167⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win1_ok : windowCheck win1 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
