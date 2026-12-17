import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win7.o0: S=96, D=131, w=41, t=40, u=18, g=0, A=989694
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 303, 320, 336, 351, 365, 378, 390, 401, 411, 420, 428, 435, 441, 446, 450, 453]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441]
private theorem hMF_o0 : cFastB 41 40 18 172 40 41 = 455 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 455 = 21 := by decide +kernel
private theorem hML_o0 : buildCMid 41 40 18 172 (nmin (131 + 1) 40) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 455 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 131 41 40 18 = (50753, 3825842, 1333527) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 96 41 40 18 80 52 0 = 537561 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 96 41 40 18 52 0 537561 = 1420207 := by decide +kernel
private theorem hTR_o0 : triRankFastB 96 131 41 40 18 = 1420207 := by
  apply triRankFastB_of_chunk
  rw [show 131 + 1 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 131 41 40 18 172 0 21 cML_o0 rIL_o0 455 40 173 0 0 = (674763, 2721453) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 131 41 40 18 172 0 21 cML_o0 rIL_o0 455 40 133 674763 2721453 = (2401884, 30139784) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 131 41 40 18 172 0 21 cML_o0 rIL_o0 455 40 93 2401884 30139784 = (3465744, 83976584) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 131 41 40 18 172 0 21 cML_o0 rIL_o0 455 40 53 3465744 83976584 = (3818404, 114442940) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 131 41 40 18 172 0 21 cML_o0 rIL_o0 455 40 13 3818404 114442940 = (3825082, 115223018) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 131 41 40 18 172 0 21 cML_o0 rIL_o0 455 13 0 3825082 115223018 = (3825082, 115223018) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 131 41 40 18 172 0 = (3825082, 115223018) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 41 + 172 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win7.lo win7.hi 1 (win7.ones 0) = true := by
  change rowCheck 3101 3200 1 ⟨96, 131, 41, 40, 18, 0, 989694⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win7.o1: S=109, D=148, w=47, t=46, u=20, g=1, A=89005
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573]
private theorem hMF_o1 : cFastB 47 46 20 195 46 47 = 587 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 587 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 47 46 20 195 (nmin (148 + 1) 46) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 587 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 148 47 46 20 = (73692, 6287927, 2214108) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 109 47 46 20 80 69 0 = 627397 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 109 47 46 20 69 0 627397 = 2348484 := by decide +kernel
private theorem hTR_o1 : triRankFastB 109 148 47 46 20 = 2348484 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 148 47 46 20 195 1 24 cML_o1 rIL_o1 587 40 202 0 0 = (770301, 3870018) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 148 47 46 20 195 1 24 cML_o1 rIL_o1 587 40 162 770301 3870018 = (3308789, 40972836) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 148 47 46 20 195 1 24 cML_o1 rIL_o1 587 40 122 3308789 40972836 = (5105783, 125621990) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 148 47 46 20 195 1 24 cML_o1 rIL_o1 587 40 82 5105783 125621990 = (5965073, 198673604) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 148 47 46 20 195 1 24 cML_o1 rIL_o1 587 40 42 5965073 198673604 = (6081649, 212309017) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 148 47 46 20 195 1 24 cML_o1 rIL_o1 587 40 2 6081649 212309017 = (6081649, 212309017) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 148 47 46 20 195 1 24 cML_o1 rIL_o1 587 2 0 6081649 212309017 = (6081649, 212309017) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 148 47 46 20 195 1 = (6081649, 212309017) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 47 + 195 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win7.lo win7.hi 1 (win7.ones 1) = true := by
  change rowCheck 3101 3200 1 ⟨109, 148, 47, 46, 20, 1, 89005⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win7.o2: S=124, D=169, w=53, t=52, u=23, g=2, A=4737
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 491, 513, 534, 554, 573, 591, 608, 624, 639, 653, 666, 678, 689, 699, 708, 716, 723, 729, 734, 738, 741]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720]
private theorem hMF_o2 : cFastB 53 52 23 222 52 53 = 743 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 743 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 53 52 23 222 (nmin (169 + 1) 52) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 743 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 169 53 52 23 = (106647, 10375609, 3625611) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 124 53 52 23 80 90 0 = 672876 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 124 53 52 23 80 10 672876 = 3825035 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 124 53 52 23 10 0 3825035 = 3850830 := by decide +kernel
private theorem hTR_o2 : triRankFastB 124 169 53 52 23 = 3850830 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 169 53 52 23 222 2 27 cML_o2 rIL_o2 743 40 235 0 0 = (889301, 5351099) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 169 53 52 23 222 2 27 cML_o2 rIL_o2 743 40 195 889301 5351099 = (4487229, 54917440) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 169 53 52 23 222 2 27 cML_o2 rIL_o2 743 40 155 4487229 54917440 = (7424005, 182053090) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 169 53 52 23 222 2 27 cML_o2 rIL_o2 743 40 115 7424005 182053090 = (9176425, 325865810) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 169 53 52 23 222 2 27 cML_o2 rIL_o2 743 40 75 9176425 325865810 = (9778205, 397041830) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 169 53 52 23 222 2 27 cML_o2 rIL_o2 743 40 35 9778205 397041830 = (9798349, 400057535) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 169 53 52 23 222 2 27 cML_o2 rIL_o2 743 35 0 9798349 400057535 = (9798349, 400057535) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 169 53 52 23 222 2 = (9798349, 400057535) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 53 + 222 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win7.lo win7.hi 1 (win7.ones 2) = true := by
  change rowCheck 3101 3200 1 ⟨124, 169, 53, 52, 23, 2, 4737⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win7.o3: S=136, D=185, w=58, t=57, u=25, g=3, A=5316
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 584, 608, 631, 653, 674, 694, 713, 731, 748, 764, 779, 793, 806, 818, 829, 839, 848, 856, 863, 869, 874, 878, 881]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882]
private theorem hMF_o3 : cFastB 58 57 25 243 57 58 = 883 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 883 = 29 := by decide +kernel
private theorem hML_o3 : buildCMid 58 57 25 243 (nmin (185 + 1) 57) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 883 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 185 58 57 25 = (138660, 14767359, 5158243) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 136 58 57 25 80 106 0 = 730173 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 136 58 57 25 80 26 730173 = 5117980 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 136 58 57 25 26 0 5117980 = 5502091 := by decide +kernel
private theorem hTR_o3 : triRankFastB 136 185 58 57 25 = 5502091 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 185 58 57 25 243 3 29 cML_o3 rIL_o3 883 40 261 0 0 = (978551, 6862735) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 185 58 57 25 243 3 29 cML_o3 rIL_o3 883 40 221 978551 6862735 = (5470275, 68123595) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 185 58 57 25 243 3 29 cML_o3 rIL_o3 883 40 181 5470275 68123595 = (9543107, 233418156) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 185 58 57 25 243 3 29 cML_o3 rIL_o3 883 40 141 9543107 233418156 = (12217727, 445681256) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 185 58 57 25 243 3 29 cML_o3 rIL_o3 883 40 101 12217727 445681256 = (13484288, 594210433) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 185 58 57 25 243 3 29 cML_o3 rIL_o3 883 40 61 13484288 594210433 = (13667957, 621784035) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 185 58 57 25 243 3 29 cML_o3 rIL_o3 883 40 21 13667957 621784035 = (13667957, 621784035) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 185 58 57 25 243 3 29 cML_o3 rIL_o3 883 21 0 13667957 621784035 = (13667957, 621784035) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 185 58 57 25 243 3 = (13667957, 621784035) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 58 + 243 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win7.lo win7.hi 1 (win7.ones 3) = true := by
  change rowCheck 3101 3200 1 ⟨136, 185, 58, 57, 25, 3, 5316⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win7.o4: S=147, D=200, w=63, t=62, u=27, g=4, A=5731
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 685, 711, 736, 760, 783, 805, 826, 846, 865, 883, 900, 916, 931, 945, 958, 970, 981, 991, 1000, 1008, 1015, 1021, 1026, 1030, 1033]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026]
private theorem hMF_o4 : cFastB 63 62 27 263 62 63 = 1035 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1035 = 32 := by decide +kernel
private theorem hML_o4 : buildCMid 63 62 27 263 (nmin (200 + 1) 62) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1035 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 200 63 62 27 = (175464, 20214933, 7088340) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 147 63 62 27 80 121 0 = 787240 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 147 63 62 27 80 41 787240 = 6121859 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 147 63 62 27 41 0 6121859 = 7513551 := by decide +kernel
private theorem hTR_o4 : triRankFastB 147 200 63 62 27 = 7513551 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 200 63 62 27 263 4 32 cML_o4 rIL_o4 1035 40 286 0 0 = (1061851, 8505432) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 200 63 62 27 263 4 32 cML_o4 rIL_o4 1035 40 246 1061851 8505432 = (6439269, 82154474) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 200 63 62 27 263 4 32 cML_o4 rIL_o4 1035 40 206 6439269 82154474 = (11849618, 287564542) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 200 63 62 27 263 4 32 cML_o4 rIL_o4 1035 40 166 11849618 287564542 = (15640398, 577053762) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 200 63 62 27 263 4 32 cML_o4 rIL_o4 1035 40 126 15640398 577053762 = (17775194, 822825190) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 200 63 62 27 263 4 32 cML_o4 rIL_o4 1035 40 86 17775194 822825190 = (18386944, 915107721) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 200 63 62 27 263 4 32 cML_o4 rIL_o4 1035 40 46 18386944 915107721 = (18396503, 916867674) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 200 63 62 27 263 4 32 cML_o4 rIL_o4 1035 40 6 18396503 916867674 = (18396503, 916867674) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 200 63 62 27 263 4 32 cML_o4 rIL_o4 1035 6 0 18396503 916867674 = (18396503, 916867674) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 200 63 62 27 263 4 = (18396503, 916867674) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 63 + 263 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win7.lo win7.hi 1 (win7.ones 4) = true := by
  change rowCheck 3101 3200 1 ⟨147, 200, 63, 62, 27, 4, 5731⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win7.o5: S=154, D=210, w=66, t=65, u=29, g=5, A=16294
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 734, 762, 789, 815, 840, 864, 887, 909, 930, 950, 969, 987, 1004, 1020, 1035, 1049, 1062, 1074, 1085, 1095, 1104, 1112, 1119, 1125, 1130, 1134, 1137]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111]
private theorem hMF_o5 : cFastB 66 65 29 276 65 66 = 1139 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1139 = 33 := by decide +kernel
private theorem hML_o5 : buildCMid 66 65 29 276 (nmin (210 + 1) 65) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1139 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 210 66 65 29 = (202775, 24523525, 8606530) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 154 66 65 29 80 131 0 = 807590 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 154 66 65 29 80 51 807590 = 6581278 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 154 66 65 29 51 0 6581278 = 9068683 := by decide +kernel
private theorem hTR_o5 : triRankFastB 154 210 66 65 29 = 9068683 := by
  apply triRankFastB_of_chunk
  rw [show 210 + 1 = 80 + 131 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 131 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 210 66 65 29 276 5 33 cML_o5 rIL_o5 1139 40 302 0 0 = (1115401, 10047784) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 210 66 65 29 276 5 33 cML_o5 rIL_o5 1139 40 262 1115401 10047784 = (7060802, 94528242) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 210 66 65 29 276 5 33 cML_o5 rIL_o5 1139 40 222 7060802 94528242 = (13446838, 331520275) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 210 66 65 29 276 5 33 cML_o5 rIL_o5 1139 40 182 13446838 331520275 = (18063738, 678998155) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 210 66 65 29 276 5 33 cML_o5 rIL_o5 1139 40 142 18063738 678998155 = (20858238, 998492035) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 210 66 65 29 276 5 33 cML_o5 rIL_o5 1139 40 102 20858238 998492035 = (21892662, 1154911597) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 210 66 65 29 276 5 33 cML_o5 rIL_o5 1139 40 62 21892662 1154911597 = (21955120, 1166391240) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 210 66 65 29 276 5 33 cML_o5 rIL_o5 1139 40 22 21955120 1166391240 = (21955120, 1166391240) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 210 66 65 29 276 5 33 cML_o5 rIL_o5 1139 22 0 21955120 1166391240 = (21955120, 1166391240) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 210 66 65 29 276 5 = (21955120, 1166391240) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 66 + 276 = 40 + 302 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 302 = 40 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 262 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win7.lo win7.hi 1 (win7.ones 5) = true := by
  change rowCheck 3101 3200 1 ⟨154, 210, 66, 65, 29, 5, 16294⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win7.o6: S=167, D=227, w=72, t=71, u=31, g=6, A=7791
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 752, 784, 816, 848, 879, 909, 938, 966, 993, 1019, 1044, 1068, 1091, 1113, 1134, 1154, 1173, 1191, 1208, 1224, 1239, 1253, 1266, 1278, 1289, 1299, 1308, 1316, 1323, 1329, 1334, 1338, 1341]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306]
private theorem hMF_o6 : cFastB 72 71 31 299 71 72 = 1343 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1343 = 36 := by decide +kernel
private theorem hML_o6 : buildCMid 72 71 31 299 (nmin (227 + 1) 71) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1343 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 227 72 71 31 = (257892, 33753974, 11918656) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 167 72 71 31 80 148 0 = 899810 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 167 72 71 31 80 68 899810 = 7410419 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 167 72 71 31 68 0 7410419 = 12535824 := by decide +kernel
private theorem hTR_o6 : triRankFastB 167 227 72 71 31 = 12535824 := by
  apply triRankFastB_of_chunk
  rw [show 227 + 1 = 80 + 148 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 148 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 227 72 71 31 299 6 36 cML_o6 rIL_o6 1343 40 331 0 0 = (1210601, 12112609) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 227 72 71 31 299 6 36 cML_o6 rIL_o6 1343 40 291 1210601 12112609 = (8112918, 112034710) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 227 72 71 31 299 6 36 cML_o6 rIL_o6 1343 40 251 8112918 112034710 = (16577384, 399621235) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 227 72 71 31 299 6 36 cML_o6 rIL_o6 1343 40 211 16577384 399621235 = (23014939, 856678147) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 227 72 71 31 299 6 36 cML_o6 rIL_o6 1343 40 171 23014939 856678147 = (27303799, 1330157487) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 227 72 71 31 299 6 36 cML_o6 rIL_o6 1343 40 131 27303799 1330157487 = (29451003, 1649384247) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 227 72 71 31 299 6 36 cML_o6 rIL_o6 1343 40 91 29451003 1649384247 = (29876203, 1727408152) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 227 72 71 31 299 6 36 cML_o6 rIL_o6 1343 40 51 29876203 1727408152 = (29876351, 1727441029) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 227 72 71 31 299 6 36 cML_o6 rIL_o6 1343 40 11 29876351 1727441029 = (29876351, 1727441029) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 227 72 71 31 299 6 36 cML_o6 rIL_o6 1343 11 0 29876351 1727441029 = (29876351, 1727441029) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 227 72 71 31 299 6 = (29876351, 1727441029) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 72 + 299 = 40 + 331 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 331 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win7.lo win7.hi 1 (win7.ones 6) = true := by
  change rowCheck 3101 3200 1 ⟨167, 227, 72, 71, 31, 6, 7791⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win7.o7: S=176, D=239, w=76, t=76, u=32, g=7, A=17162
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 891, 924, 957, 989, 1020, 1050, 1079, 1107, 1134, 1160, 1185, 1209, 1232, 1254, 1275, 1295, 1314, 1332, 1349, 1365, 1380, 1394, 1407, 1419, 1430, 1440, 1449, 1457, 1464, 1470, 1475, 1479, 1482, 1484]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476]
private theorem hMF_o7 : cFastB 76 76 32 315 76 76 = 1485 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1485 = 38 := by decide +kernel
private theorem hML_o7 : buildCMid 76 76 32 315 (nmin (239 + 1) 76) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1485 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 239 76 76 32 = (299970, 41353290, 14604502) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 176 76 76 32 80 160 0 = 950610 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 176 76 76 32 80 80 950610 = 7854329 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 176 76 76 32 80 0 7854329 = 15375359 := by decide +kernel
private theorem hTR_o7 : triRankFastB 176 239 76 76 32 = 15375359 := by
  apply triRankFastB_of_chunk
  rw [show 239 + 1 = 80 + 160 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 160 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 239 76 76 32 315 7 38 cML_o7 rIL_o7 1485 40 351 0 0 = (1276051, 14041389) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 239 76 76 32 315 7 38 cML_o7 rIL_o7 1485 40 311 1276051 14041389 = (8748212, 127586435) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 239 76 76 32 315 7 38 cML_o7 rIL_o7 1485 40 271 8748212 127586435 = (18786620, 455618574) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 239 76 76 32 315 7 38 cML_o7 rIL_o7 1485 40 231 18786620 455618574 = (26632381, 995988715) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 239 76 76 32 315 7 38 cML_o7 rIL_o7 1485 40 191 26632381 995988715 = (32103201, 1588987855) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 239 76 76 32 315 7 38 cML_o7 rIL_o7 1485 40 151 32103201 1588987855 = (35198277, 2044703989) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 239 76 76 32 315 7 38 cML_o7 rIL_o7 1485 40 111 35198277 2044703989 = (36136687, 2217185411) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 239 76 76 32 315 7 38 cML_o7 rIL_o7 1485 40 71 36136687 2217185411 = (36163395, 2223006355) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 239 76 76 32 315 7 38 cML_o7 rIL_o7 1485 40 31 36163395 2223006355 = (36163395, 2223006355) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 239 76 76 32 315 7 38 cML_o7 rIL_o7 1485 31 0 36163395 2223006355 = (36163395, 2223006355) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 239 76 76 32 315 7 = (36163395, 2223006355) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 76 + 315 = 40 + 351 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 351 = 40 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 311 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win7.lo win7.hi 1 (win7.ones 7) = true := by
  change rowCheck 3101 3200 1 ⟨176, 239, 76, 76, 32, 7, 17162⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win7.o8: S=217, D=295, w=93, t=88, u=42, g=11, A=43188
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1247, 1290, 1333, 1375, 1416, 1456, 1495, 1533, 1570, 1606, 1641, 1675, 1708, 1740, 1771, 1801, 1830, 1858, 1885, 1911, 1936, 1960, 1983, 2005, 2026, 2046, 2065, 2083, 2100, 2116, 2131, 2145, 2158, 2170, 2181, 2191, 2200, 2208, 2215]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827, 1872, 1918, 1964, 2011, 2058, 2106, 2154, 2203]
private theorem hMF_o8 : cFastB 93 88 42 388 88 93 = 2221 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2221 = 47 := by decide +kernel
private theorem hML_o8 : buildCMid 93 88 42 388 (nmin (295 + 1) 88) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 11 2221 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 295 93 88 42 = (554797, 94239985, 33221874) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 217 93 88 42 80 216 0 = 1090791 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 217 93 88 42 80 136 1090791 = 9443213 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 217 93 88 42 80 56 9443213 = 29716970 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 217 93 88 42 56 0 29716970 = 35061582 := by decide +kernel
private theorem hTR_o8 : triRankFastB 217 295 93 88 42 = 35061582 := by
  apply triRankFastB_of_chunk
  rw [show 295 + 1 = 80 + 216 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 216 = 80 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 136 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 295 93 88 42 388 11 47 cML_o8 rIL_o8 2221 40 441 0 0 = (1585451, 23778221) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 295 93 88 42 388 11 47 cML_o8 rIL_o8 2221 40 401 1585451 23778221 = (11190991, 205956211) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 295 93 88 42 388 11 47 cML_o8 rIL_o8 2221 40 361 11190991 205956211 = (30124456, 742858140) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 295 93 88 42 388 11 47 cML_o8 rIL_o8 2221 40 321 30124456 742858140 = (47021121, 1740074618) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 295 93 88 42 388 11 47 cML_o8 rIL_o8 2221 40 281 47021121 1740074618 = (60411221, 3054713178) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 295 93 88 42 388 11 47 cML_o8 rIL_o8 2221 40 241 60411221 3054713178 = (70247721, 4410740538) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 295 93 88 42 388 11 47 cML_o8 rIL_o8 2221 40 201 70247721 4410740538 = (76530621, 5523868698) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 295 93 88 42 388 11 47 cML_o8 rIL_o8 2221 40 161 76530621 5523868698 = (79349947, 6130841504) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 295 93 88 42 388 11 47 cML_o8 rIL_o8 2221 40 121 79349947 6130841504 = (79800037, 6243782529) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 295 93 88 42 388 11 47 cML_o8 rIL_o8 2221 40 81 79800037 6243782529 = (79800037, 6243782529) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 295 93 88 42 388 11 47 cML_o8 rIL_o8 2221 40 41 79800037 6243782529 = (79800037, 6243782529) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 295 93 88 42 388 11 47 cML_o8 rIL_o8 2221 40 1 79800037 6243782529 = (79800037, 6243782529) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 295 93 88 42 388 11 47 cML_o8 rIL_o8 2221 1 0 79800037 6243782529 = (79800037, 6243782529) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 295 93 88 42 388 11 = (79800037, 6243782529) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 93 + 388 = 40 + 441 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 441 = 40 + 401 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 401 = 40 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 361 = 40 + 321 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 321 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win7.lo win7.hi 1 (win7.ones 8) = true := by
  change rowCheck 3101 3200 1 ⟨217, 295, 93, 88, 42, 11, 43188⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win7.h0: S=34, D=46, w=14, t=13, u=6, g=1, A=77
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_h0 : cFastB 14 13 6 60 13 14 = 62 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 62 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 14 13 6 60 (nmin (46 + 1) 13) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 62 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 46 14 13 6 = (2487, 65454, 21826) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 34 14 13 6 47 0 0 = 25535 := by decide +kernel
private theorem hTR_h0 : triRankFastB 34 46 14 13 6 = 25535 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 46 14 13 6 60 1 7 cML_h0 rIL_h0 62 40 34 0 0 = (53893, 545123) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 46 14 13 6 60 1 7 cML_h0 rIL_h0 62 34 0 53893 545123 = (59625, 727148) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 46 14 13 6 60 1 = (59625, 727148) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 14 + 60 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win7.lo win7.hi 2 (win7.h0) = true := by
  change rowCheck 3101 3200 2 ⟨34, 46, 14, 13, 6, 1, 77⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win7.h1: S=105, D=143, w=45, t=45, u=20, g=14, A=149
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543, 545]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526]
private theorem hMF_h1 : cFastB 45 45 20 188 45 45 = 546 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 546 = 23 := by decide +kernel
private theorem hML_h1 : buildCMid 45 45 20 188 (nmin (143 + 1) 45) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 14 546 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 143 45 45 20 = (66339, 5464186, 1918175) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 105 45 45 20 80 64 0 = 595365 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 105 45 45 20 64 0 595365 = 2031264 := by decide +kernel
private theorem hTR_h1 : triRankFastB 105 143 45 45 20 = 2031264 := by
  apply triRankFastB_of_chunk
  rw [show 143 + 1 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 143 45 45 20 188 14 23 cML_h1 rIL_h1 546 40 193 0 0 = (663201, 11959029) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 143 45 45 20 188 14 23 cML_h1 rIL_h1 546 40 153 663201 11959029 = (2541026, 74496756) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 143 45 45 20 188 14 23 cML_h1 rIL_h1 546 40 113 2541026 74496756 = (3584266, 148965336) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 143 45 45 20 188 14 23 cML_h1 rIL_h1 546 40 73 3584266 148965336 = (3808557, 172623090) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 143 45 45 20 188 14 23 cML_h1 rIL_h1 546 40 33 3808557 172623090 = (3808557, 172623090) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 143 45 45 20 188 14 23 cML_h1 rIL_h1 546 33 0 3808557 172623090 = (3808557, 172623090) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 143 45 45 20 188 14 = (3808557, 172623090) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 45 + 188 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win7.lo win7.hi 2 (win7.h1) = true := by
  change rowCheck 3101 3200 2 ⟨105, 143, 45, 45, 20, 14, 149⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win7_ok : windowCheck win7 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
