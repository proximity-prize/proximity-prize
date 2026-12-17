import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win5.o0: S=105, D=143, w=44, t=44, u=21, g=0, A=62296
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 318, 338, 357, 375, 392, 408, 423, 437, 450, 462, 473, 483, 492, 500, 507, 513, 518, 522, 525, 527]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506]
private theorem hMF_o0 : cFastB 44 44 21 187 44 44 = 528 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 528 = 22 := by decide +kernel
private theorem hML_o0 : buildCMid 44 44 21 187 (nmin (143 + 1) 44) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 528 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 143 44 44 21 = (64416, 5291044, 1830906) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 105 44 44 21 80 64 0 = 570692 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 105 44 44 21 64 0 570692 = 1979972 := by decide +kernel
private theorem hTR_o0 : triRankFastB 105 143 44 44 21 = 1979972 := by
  apply triRankFastB_of_chunk
  rw [show 143 + 1 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 191 0 0 = (746501, 3005161) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 151 746501 3005161 = (2994330, 34758810) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 111 2994330 34758810 = (4528480, 107369584) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 71 4528480 107369584 = (5220120, 166090352) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 31 5220120 166090352 = (5291044, 174314180) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 31 0 5291044 174314180 = (5291044, 174314180) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 143 44 44 21 187 0 = (5291044, 174314180) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 44 + 187 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win5.lo win5.hi 1 (win5.ones 0) = true := by
  change rowCheck 2211 2440 1 ⟨105, 143, 44, 44, 21, 0, 62296⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win5.o1: S=113, D=154, w=49, t=49, u=23, g=1, A=46908
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 395, 417, 438, 458, 477, 495, 512, 528, 543, 557, 570, 582, 593, 603, 612, 620, 627, 633, 638, 642, 645, 647]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647]
private theorem hMF_o1 : cFastB 49 49 23 203 49 49 = 648 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 648 = 25 := by decide +kernel
private theorem hML_o1 : buildCMid 49 49 23 203 (nmin (154 + 1) 49) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 648 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 154 49 49 23 = (84564, 7512156, 2673792) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 113 49 49 23 80 75 0 = 654962 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 113 49 49 23 75 0 654962 = 2776623 := by decide +kernel
private theorem hTR_o1 : triRankFastB 113 154 49 49 23 = 2776623 := by
  apply triRankFastB_of_chunk
  rw [show 154 + 1 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 154 49 49 23 203 1 25 cML_o1 rIL_o1 648 40 212 0 0 = (806001, 4047552) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 154 49 49 23 203 1 25 cML_o1 rIL_o1 648 40 172 806001 4047552 = (3717366, 43649035) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 154 49 49 23 203 1 25 cML_o1 rIL_o1 648 40 132 3717366 43649035 = (5897640, 140977803) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 154 49 49 23 203 1 25 cML_o1 rIL_o1 648 40 92 5897640 140977803 = (7042715, 235961273) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 154 49 49 23 203 1 25 cML_o1 rIL_o1 648 40 52 7042715 235961273 = (7277375, 263278566) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 154 49 49 23 203 1 25 cML_o1 rIL_o1 648 40 12 7277375 263278566 = (7277376, 263278720) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 154 49 49 23 203 1 25 cML_o1 rIL_o1 648 12 0 7277376 263278720 = (7277376, 263278720) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 154 49 49 23 203 1 = (7277376, 263278720) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 49 + 203 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win5.lo win5.hi 1 (win5.ones 1) = true := by
  change rowCheck 2211 2440 1 ⟨113, 154, 49, 49, 23, 1, 46908⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win5.o2: S=128, D=174, w=54, t=53, u=23, g=2, A=23454
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 515, 537, 558, 578, 597, 615, 632, 648, 663, 677, 690, 702, 713, 723, 732, 740, 747, 753, 758, 762, 765]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747]
private theorem hMF_o2 : cFastB 54 53 23 228 53 54 = 767 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 767 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 54 53 23 228 (nmin (174 + 1) 53) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 767 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 174 54 53 23 = (113543, 11358302, 3926858) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 128 54 53 23 80 95 0 = 676452 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 128 54 53 23 80 15 676452 = 4174108 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 128 54 53 23 15 0 4174108 = 4254008 := by decide +kernel
private theorem hTR_o2 : triRankFastB 128 174 54 53 23 = 4254008 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 174 54 53 23 228 2 27 cML_o2 rIL_o2 767 40 242 0 0 = (919051, 5528794) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 174 54 53 23 228 2 27 cML_o2 rIL_o2 767 40 202 919051 5528794 = (4737651, 57101892) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 174 54 53 23 228 2 27 cML_o2 rIL_o2 767 40 162 4737651 57101892 = (7938613, 192719631) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 174 54 53 23 228 2 27 cML_o2 rIL_o2 767 40 122 7938613 192719631 = (9918673, 353512671) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 174 54 53 23 228 2 27 cML_o2 rIL_o2 767 40 82 9918673 353512671 = (10692399, 444885964) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 174 54 53 23 228 2 27 cML_o2 rIL_o2 767 40 42 10692399 444885964 = (10741261, 452192878) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 174 54 53 23 228 2 27 cML_o2 rIL_o2 767 40 2 10741261 452192878 = (10741261, 452192878) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 174 54 53 23 228 2 27 cML_o2 rIL_o2 767 2 0 10741261 452192878 = (10741261, 452192878) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 174 54 53 23 228 2 = (10741261, 452192878) := by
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
  change rowCheck 2211 2440 1 ⟨128, 174, 54, 53, 23, 2, 23454⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win5.o3: S=137, D=186, w=59, t=59, u=28, g=3, A=3440
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912]
private theorem hMF_o3 : cFastB 59 59 28 245 59 59 = 928 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem hML_o3 : buildCMid 59 59 28 245 (nmin (186 + 1) 59) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 928 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 186 59 59 28 = (146160, 15676704, 5574438) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 137 59 59 28 80 107 0 = 778548 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 137 59 59 28 80 27 778548 = 5413634 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 137 59 59 28 27 0 5413634 = 5842979 := by decide +kernel
private theorem hTR_o3 : triRankFastB 137 186 59 59 28 = 5842979 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 186 59 59 28 245 3 30 cML_o3 rIL_o3 928 40 264 0 0 = (984501, 6904224) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 186 59 59 28 245 3 30 cML_o3 rIL_o3 928 40 224 984501 6904224 = (5653876, 68747476) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 186 59 59 28 245 3 30 cML_o3 rIL_o3 928 40 184 5653876 68747476 = (10003060, 239335555) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 186 59 59 28 245 3 30 cML_o3 rIL_o3 928 40 144 10003060 239335555 = (12887340, 463907115) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 186 59 59 28 245 3 30 cML_o3 rIL_o3 928 40 104 12887340 463907115 = (14290675, 626509263) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 186 59 59 28 245 3 30 cML_o3 rIL_o3 928 40 64 14290675 626509263 = (14520119, 660705854) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 186 59 59 28 245 3 30 cML_o3 rIL_o3 928 40 24 14520119 660705854 = (14520119, 660705854) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 186 59 59 28 245 3 30 cML_o3 rIL_o3 928 24 0 14520119 660705854 = (14520119, 660705854) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 186 59 59 28 245 3 = (14520119, 660705854) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 59 + 245 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win5.lo win5.hi 1 (win5.ones 3) = true := by
  change rowCheck 2211 2440 1 ⟨137, 186, 59, 59, 28, 3, 3440⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win5.o4: S=150, D=204, w=65, t=64, u=30, g=4, A=2241
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092]
private theorem hMF_o4 : cFastB 65 64 30 269 64 65 = 1115 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1115 = 33 := by decide +kernel
private theorem hML_o4 : buildCMid 65 64 30 269 (nmin (204 + 1) 64) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1115 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 204 65 64 30 = (192370, 22640620, 8069810) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 150 65 64 30 80 125 0 = 841191 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 150 65 64 30 80 45 841191 = 6572212 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 150 65 64 30 45 0 6572212 = 8390367 := by decide +kernel
private theorem hTR_o4 : triRankFastB 150 204 65 64 30 = 8390367 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 204 65 64 30 269 4 33 cML_o4 rIL_o4 1115 40 294 0 0 = (1085651, 8695188) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 204 65 64 30 269 4 33 cML_o4 rIL_o4 1115 40 254 1085651 8695188 = (6810201, 84376859) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 204 65 64 30 269 4 33 cML_o4 rIL_o4 1115 40 214 6810201 84376859 = (12870789, 301586442) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 204 65 64 30 269 4 33 cML_o4 rIL_o4 1115 40 174 12870789 301586442 = (17203129, 621487182) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 204 65 64 30 269 4 33 cML_o4 rIL_o4 1115 40 134 17203129 621487182 = (19751469, 908823122) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 204 65 64 30 269 4 33 cML_o4 rIL_o4 1115 40 94 19751469 908823122 = (20609764, 1036817927) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 204 65 64 30 269 4 33 cML_o4 rIL_o4 1115 40 54 20609764 1036817927 = (20643958, 1043029386) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 204 65 64 30 269 4 33 cML_o4 rIL_o4 1115 40 14 20643958 1043029386 = (20643958, 1043029386) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 204 65 64 30 269 4 33 cML_o4 rIL_o4 1115 14 0 20643958 1043029386 = (20643958, 1043029386) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 204 65 64 30 269 4 = (20643958, 1043029386) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 65 + 269 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win5.lo win5.hi 1 (win5.ones 4) = true := by
  change rowCheck 2211 2440 1 ⟨150, 204, 65, 64, 30, 4, 2241⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win5.o5: S=159, D=216, w=69, t=69, u=33, g=5, A=2268
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 730, 762, 793, 823, 852, 880, 907, 933, 958, 982, 1005, 1027, 1048, 1068, 1087, 1105, 1122, 1138, 1153, 1167, 1180, 1192, 1203, 1213, 1222, 1230, 1237, 1243, 1248, 1252, 1255, 1257]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251]
private theorem hMF_o5 : cFastB 69 69 33 285 69 69 = 1258 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1258 = 35 := by decide +kernel
private theorem hML_o5 : buildCMid 69 69 33 285 (nmin (216 + 1) 69) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1258 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 216 69 69 33 = (229585, 28623274, 10249878) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 159 69 69 33 80 137 0 = 901546 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 159 69 69 33 80 57 901546 = 7231591 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 159 69 69 33 57 0 7231591 = 10619659 := by decide +kernel
private theorem hTR_o5 : triRankFastB 159 216 69 69 33 = 10619659 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 216 69 69 33 285 5 35 cML_o5 rIL_o5 1258 40 314 0 0 = (1151101, 10368118) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 216 69 69 33 285 5 35 cML_o5 rIL_o5 1258 40 274 1151101 10368118 = (7562233, 98065551) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 216 69 69 33 285 5 35 cML_o5 rIL_o5 1258 40 234 7562233 98065551 = (14992587, 352261373) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 216 69 69 33 285 5 35 cML_o5 rIL_o5 1258 40 194 14992587 352261373 = (20504115, 746902906) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 216 69 69 33 285 5 35 cML_o5 rIL_o5 1258 40 154 20504115 746902906 = (24002875, 1134618166) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 216 69 69 33 285 5 35 cML_o5 rIL_o5 1258 40 114 24002875 1134618166 = (25520390, 1359743188) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 216 69 69 33 285 5 35 cML_o5 rIL_o5 1258 40 74 25520390 1359743188 = (25698742, 1392110898) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 216 69 69 33 285 5 35 cML_o5 rIL_o5 1258 40 34 25698742 1392110898 = (25698742, 1392110898) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 216 69 69 33 285 5 35 cML_o5 rIL_o5 1258 34 0 25698742 1392110898 = (25698742, 1392110898) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 216 69 69 33 285 5 = (25698742, 1392110898) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 69 + 285 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win5.lo win5.hi 1 (win5.ones 5) = true := by
  change rowCheck 2211 2440 1 ⟨159, 216, 69, 69, 33, 5, 2268⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win5.o6: S=158, D=214, w=70, t=70, u=32, g=6, A=24416
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 791, 822, 852, 881, 909, 936, 962, 987, 1011, 1034, 1056, 1077, 1097, 1116, 1134, 1151, 1167, 1182, 1196, 1209, 1221, 1232, 1242, 1251, 1259, 1266, 1272, 1277, 1281, 1284, 1286]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269]
private theorem hMF_o6 : cFastB 70 70 32 284 70 70 = 1287 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1287 = 35 := by decide +kernel
private theorem hML_o6 : buildCMid 70 70 32 284 (nmin (214 + 1) 70) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1287 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 214 70 70 32 = (231660, 28701816, 10457832) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 158 70 70 32 80 135 0 = 972440 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 158 70 70 32 80 55 972440 = 7518788 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 158 70 70 32 55 0 7518788 = 10647792 := by decide +kernel
private theorem hTR_o6 : triRankFastB 158 214 70 70 32 = 10647792 := by
  apply triRankFastB_of_chunk
  rw [show 214 + 1 = 80 + 135 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 135 = 80 + 55 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 214 70 70 32 284 6 35 cML_o6 rIL_o6 1287 40 314 0 0 = (1133251, 11341202) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 214 70 70 32 284 6 35 cML_o6 rIL_o6 1287 40 274 1133251 11341202 = (7475179, 104170589) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 214 70 70 32 284 6 35 cML_o6 rIL_o6 1287 40 234 7475179 104170589 = (14893236, 365914801) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 214 70 70 32 284 6 35 cML_o6 rIL_o6 1287 40 194 14893236 365914801 = (20343201, 762519838) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 214 70 70 32 284 6 35 cML_o6 rIL_o6 1287 40 154 20343201 762519838 = (23733981, 1142097898) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 214 70 70 32 284 6 35 cML_o6 rIL_o6 1287 40 114 23733981 1142097898 = (25113547, 1348060461) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 214 70 70 32 284 6 35 cML_o6 rIL_o6 1287 40 74 25113547 1348060461 = (25241388, 1371372275) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 214 70 70 32 284 6 35 cML_o6 rIL_o6 1287 40 34 25241388 1371372275 = (25241388, 1371372275) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 214 70 70 32 284 6 35 cML_o6 rIL_o6 1287 34 0 25241388 1371372275 = (25241388, 1371372275) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 214 70 70 32 284 6 = (25241388, 1371372275) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 70 + 284 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win5.lo win5.hi 1 (win5.ones 6) = true := by
  change rowCheck 2211 2440 1 ⟨158, 214, 70, 70, 32, 6, 24416⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win5.o7: S=166, D=226, w=72, t=71, u=34, g=7, A=42547
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 804, 837, 869, 900, 930, 959, 987, 1014, 1040, 1065, 1089, 1112, 1134, 1155, 1175, 1194, 1212, 1229, 1245, 1260, 1274, 1287, 1299, 1310, 1320, 1329, 1337, 1344, 1350, 1355, 1359, 1362]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360]
private theorem hMF_o7 : cFastB 72 71 34 298 71 72 = 1364 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1364 = 36 := by decide +kernel
private theorem hML_o7 : buildCMid 72 71 34 298 (nmin (226 + 1) 71) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1364 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 226 72 71 34 = (260560, 33974505, 12130865) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 166 72 71 34 80 147 0 = 914551 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 166 72 71 34 80 67 914551 = 7524870 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 166 72 71 34 67 0 7524870 = 12550590 := by decide +kernel
private theorem hTR_o7 : triRankFastB 166 226 72 71 34 = 12550590 := by
  apply triRankFastB_of_chunk
  rw [show 226 + 1 = 80 + 147 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 147 = 80 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 226 72 71 34 298 7 36 cML_o7 rIL_o7 1364 40 330 0 0 = (1198701, 13192632) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 226 72 71 34 298 7 36 cML_o7 rIL_o7 1364 40 290 1198701 13192632 = (8069046, 119105809) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 226 72 71 34 298 7 36 cML_o7 rIL_o7 1364 40 250 8069046 119105809 = (16535638, 418068377) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 226 72 71 34 298 7 36 cML_o7 rIL_o7 1364 40 210 16535638 418068377 = (22924439, 882661858) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 226 72 71 34 298 7 36 cML_o7 rIL_o7 1364 40 170 22924439 882661858 = (27130879, 1354166538) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 226 72 71 34 298 7 36 cML_o7 rIL_o7 1364 40 130 27130879 1354166538 = (29165709, 1659846568) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 226 72 71 34 298 7 36 cML_o7 rIL_o7 1364 40 90 29165709 1659846568 = (29520869, 1725412620) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 226 72 71 34 298 7 36 cML_o7 rIL_o7 1364 40 50 29520869 1725412620 = (29520869, 1725412620) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 226 72 71 34 298 7 36 cML_o7 rIL_o7 1364 40 10 29520869 1725412620 = (29520869, 1725412620) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 226 72 71 34 298 7 36 cML_o7 rIL_o7 1364 10 0 29520869 1725412620 = (29520869, 1725412620) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 226 72 71 34 298 7 = (29520869, 1725412620) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 72 + 298 = 40 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 330 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win5.lo win5.hi 1 (win5.ones 7) = true := by
  change rowCheck 2211 2440 1 ⟨166, 226, 72, 71, 34, 7, 42547⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win5.o8: S=182, D=246, w=83, t=83, u=35, g=8, A=10617
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1026, 1062, 1098, 1134, 1169, 1203, 1236, 1268, 1299, 1329, 1358, 1386, 1413, 1439, 1464, 1488, 1511, 1533, 1554, 1574, 1593, 1611, 1628, 1644, 1659, 1673, 1686, 1698, 1709, 1719, 1728, 1736, 1743, 1749, 1754, 1758, 1761, 1763]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741]
private theorem hMF_o8 : cFastB 83 83 35 329 83 83 = 1764 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1764 = 42 := by decide +kernel
private theorem hML_o8 : buildCMid 83 83 35 329 (nmin (246 + 1) 83) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1764 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 246 83 83 35 = (362502, 51838080, 19247718) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 182 83 83 35 80 167 0 = 1225920 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 182 83 83 35 80 87 1225920 = 9368625 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 182 83 83 35 80 7 9368625 = 19116279 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 182 83 83 35 7 0 19116279 = 19131189 := by decide +kernel
private theorem hTR_o8 : triRankFastB 182 246 83 83 35 = 19131189 := by
  apply triRankFastB_of_chunk
  rw [show 246 + 1 = 80 + 167 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 167 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 246 83 83 35 329 8 42 cML_o8 rIL_o8 1764 40 372 0 0 = (1311751, 15744874) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 246 83 83 35 329 8 42 cML_o8 rIL_o8 1764 40 332 1311751 15744874 = (9101801, 140633153) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 246 83 83 35 329 8 42 cML_o8 rIL_o8 1764 40 292 9101801 140633153 = (21482636, 505550072) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 246 83 83 35 329 8 42 cML_o8 rIL_o8 1764 40 252 21482636 505550072 = (31446026, 1136980187) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 246 83 83 35 329 8 42 cML_o8 rIL_o8 1764 40 212 31446026 1136980187 = (38598026, 1872068227) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 246 83 83 35 329 8 42 cML_o8 rIL_o8 1764 40 172 38598026 1872068227 = (42927627, 2486417231) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 246 83 83 35 329 8 42 cML_o8 rIL_o8 1764 40 132 42927627 2486417231 = (44576947, 2782262348) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 246 83 83 35 329 8 42 cML_o8 rIL_o8 1764 40 92 44576947 2782262348 = (44715498, 2811852439) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 246 83 83 35 329 8 42 cML_o8 rIL_o8 1764 40 52 44715498 2811852439 = (44715498, 2811852439) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 246 83 83 35 329 8 42 cML_o8 rIL_o8 1764 40 12 44715498 2811852439 = (44715498, 2811852439) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 246 83 83 35 329 8 42 cML_o8 rIL_o8 1764 12 0 44715498 2811852439 = (44715498, 2811852439) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 246 83 83 35 329 8 = (44715498, 2811852439) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 83 + 329 = 40 + 372 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 372 = 40 + 332 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 332 = 40 + 292 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 292 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win5.lo win5.hi 1 (win5.ones 8) = true := by
  change rowCheck 2211 2440 1 ⟨182, 246, 83, 83, 35, 8, 10617⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win5.o9: S=148, D=202, w=63, t=63, u=31, g=1, A=590
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 591, 621, 650, 678, 705, 731, 756, 780, 803, 825, 846, 866, 885, 903, 920, 936, 951, 965, 978, 990, 1001, 1011, 1020, 1028, 1035, 1041, 1046, 1050, 1053, 1055]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053]
private theorem hMF_o9 : cFastB 63 63 31 265 63 63 = 1056 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1056 = 32 := by decide +kernel
private theorem hML_o9 : buildCMid 63 63 31 265 (nmin (202 + 1) 63) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1056 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 202 63 63 31 = (181104, 21051008, 7390416) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 148 63 63 31 80 123 0 = 773691 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 148 63 63 31 80 43 773691 = 6186384 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 148 63 63 31 43 0 6186384 = 7784673 := by decide +kernel
private theorem hTR_o9 : triRankFastB 148 202 63 63 31 = 7784673 := by
  apply triRankFastB_of_chunk
  rw [show 202 + 1 = 80 + 123 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 123 = 80 + 43 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 202 63 63 31 265 1 32 cML_o9 rIL_o9 1056 40 288 0 0 = (1091601, 5467824) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 202 63 63 31 265 1 32 cML_o9 rIL_o9 1056 40 248 1091601 5467824 = (6723615, 62650201) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 202 63 63 31 265 1 32 cML_o9 rIL_o9 1056 40 208 6723615 62650201 = (12622279, 246145322) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 202 63 63 31 265 1 32 cML_o9 rIL_o9 1056 40 168 12622279 246145322 = (16910148, 539445958) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 202 63 63 31 265 1 32 cML_o9 rIL_o9 1056 40 128 16910148 539445958 = (19508428, 818425598) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 202 63 63 31 265 1 32 cML_o9 rIL_o9 1056 40 88 19508428 818425598 = (20479447, 958264186) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 202 63 63 31 265 1 32 cML_o9 rIL_o9 1056 40 48 20479447 958264186 = (20540203, 968958600) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 202 63 63 31 265 1 32 cML_o9 rIL_o9 1056 40 8 20540203 968958600 = (20540203, 968958600) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 202 63 63 31 265 1 32 cML_o9 rIL_o9 1056 8 0 20540203 968958600 = (20540203, 968958600) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 202 63 63 31 265 1 = (20540203, 968958600) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 63 + 265 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win5.lo win5.hi 1 (win5.ones 9) = true := by
  change rowCheck 2211 2440 1 ⟨148, 202, 63, 63, 31, 1, 590⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win5.h0: S=45, D=61, w=18, t=18, u=8, g=1, A=81
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 71, 78, 84, 89, 93, 96, 98]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem hMF_h0 : cFastB 18 18 8 79 18 18 = 99 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 99 = 9 := by decide +kernel
private theorem hML_h0 : buildCMid 18 18 8 79 (nmin (61 + 1) 18) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 99 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 61 18 18 8 = (5247, 182820, 60201) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 45 18 18 8 62 0 0 = 70838 := by decide +kernel
private theorem hTR_h0 : triRankFastB 45 61 18 18 8 = 70838 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 61 18 18 8 79 1 9 cML_h0 rIL_h0 99 40 57 0 0 = (121941, 1097378) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 61 18 18 8 79 1 9 cML_h0 rIL_h0 99 40 17 121941 1097378 = (169921, 2669531) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 61 18 18 8 79 1 9 cML_h0 rIL_h0 99 17 0 169921 2669531 = (169921, 2669531) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 61 18 18 8 79 1 = (169921, 2669531) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 18 + 79 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win5.lo win5.hi 2 (win5.h0) = true := by
  change rowCheck 2211 2440 2 ⟨45, 61, 18, 18, 8, 1, 81⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win5.h1: S=112, D=152, w=49, t=49, u=23, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 395, 417, 438, 458, 477, 495, 512, 528, 543, 557, 570, 582, 593, 603, 612, 620, 627, 633, 638, 642, 645, 647]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632]
private theorem hMF_h1 : cFastB 49 49 23 201 49 49 = 648 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 648 = 25 := by decide +kernel
private theorem hML_h1 : buildCMid 49 49 23 201 (nmin (152 + 1) 49) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 648 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 152 49 49 23 = (83268, 7313220, 2631736) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 112 49 49 23 80 73 0 = 680274 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 112 49 49 23 73 0 680274 = 2719221 := by decide +kernel
private theorem hTR_h1 : triRankFastB 112 152 49 49 23 = 2719221 := by
  apply triRankFastB_of_chunk
  rw [show 152 + 1 = 80 + 73 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 152 49 49 23 201 15 25 cML_h1 rIL_h1 648 40 210 0 0 = (710801, 13525342) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 152 49 49 23 201 15 25 cML_h1 rIL_h1 648 40 170 710801 13525342 = (3102840, 89892885) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 152 49 49 23 201 15 25 cML_h1 rIL_h1 648 40 130 3102840 89892885 = (4593560, 192873765) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 152 49 49 23 201 15 25 cML_h1 rIL_h1 648 40 90 4593560 192873765 = (5064844, 242538851) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 152 49 49 23 201 15 25 cML_h1 rIL_h1 648 40 50 5064844 242538851 = (5069204, 243145722) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 152 49 49 23 201 15 25 cML_h1 rIL_h1 648 40 10 5069204 243145722 = (5069204, 243145722) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 152 49 49 23 201 15 25 cML_h1 rIL_h1 648 10 0 5069204 243145722 = (5069204, 243145722) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 152 49 49 23 201 15 = (5069204, 243145722) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 49 + 201 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win5.lo win5.hi 2 (win5.h1) = true := by
  change rowCheck 2211 2440 2 ⟨112, 152, 49, 49, 23, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win5_ok : windowCheck win5 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
