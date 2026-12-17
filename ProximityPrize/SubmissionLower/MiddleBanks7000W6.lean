import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win6.o0: S=105, D=143, w=44, t=44, u=21, g=0, A=67658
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
private theorem row_o0_ok : rowCheck win6.lo win6.hi 1 (win6.ones 0) = true := by
  change rowCheck 2441 2650 1 ⟨105, 143, 44, 44, 21, 0, 67658⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win6.o1: S=115, D=156, w=49, t=49, u=23, g=1, A=253600
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 395, 417, 438, 458, 477, 495, 512, 528, 543, 557, 570, 582, 593, 603, 612, 620, 627, 633, 638, 642, 645, 647]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647]
private theorem hMF_o1 : cFastB 49 49 23 205 49 49 = 648 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 648 = 25 := by decide +kernel
private theorem hML_o1 : buildCMid 49 49 23 205 (nmin (156 + 1) 49) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 648 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 156 49 49 23 = (85860, 7713684, 2715848) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 115 49 49 23 80 77 0 = 654962 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 115 49 49 23 77 0 654962 = 2893263 := by decide +kernel
private theorem hTR_o1 : triRankFastB 115 156 49 49 23 = 2893263 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 156 49 49 23 205 1 25 cML_o1 rIL_o1 648 40 214 0 0 = (817901, 4106730) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 156 49 49 23 205 1 25 cML_o1 rIL_o1 648 40 174 817901 4106730 = (3778990, 44396959) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 156 49 49 23 205 1 25 cML_o1 rIL_o1 648 40 134 3778990 44396959 = (6011104, 144130299) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 156 49 49 23 205 1 25 cML_o1 rIL_o1 648 40 94 6011104 144130299 = (7207938, 243580383) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 156 49 49 23 205 1 25 cML_o1 rIL_o1 648 40 54 7207938 243580383 = (7475198, 274840192) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 156 49 49 23 205 1 25 cML_o1 rIL_o1 648 40 14 7475198 274840192 = (7475304, 274856284) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 156 49 49 23 205 1 25 cML_o1 rIL_o1 648 14 0 7475304 274856284 = (7475304, 274856284) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 156 49 49 23 205 1 = (7475304, 274856284) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 49 + 205 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win6.lo win6.hi 1 (win6.ones 1) = true := by
  change rowCheck 2441 2650 1 ⟨115, 156, 49, 49, 23, 1, 253600⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win6.o2: S=125, D=170, w=54, t=54, u=25, g=2, A=67658
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775]
private theorem hMF_o2 : cFastB 54 54 25 224 54 54 = 780 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 54 54 25 224 (nmin (170 + 1) 54) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 780 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 170 54 54 25 = (112320, 11012365, 3913130) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 125 54 54 25 80 91 0 = 715360 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 125 54 54 25 80 11 715360 = 4055516 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 125 54 54 25 11 0 4055516 = 4089121 := by decide +kernel
private theorem hTR_o2 : triRankFastB 125 170 54 54 25 = 4089121 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 170 54 54 25 224 2 27 cML_o2 rIL_o2 780 40 238 0 0 = (895251, 5386638) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 170 54 54 25 224 2 27 cML_o2 rIL_o2 780 40 198 895251 5386638 = (4653164, 55518308) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 170 54 54 25 224 2 27 cML_o2 rIL_o2 780 40 158 4653164 55518308 = (7792846, 187285528) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 170 54 54 25 224 2 27 cML_o2 rIL_o2 780 40 118 7792846 187285528 = (9691206, 340466168) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 170 54 54 25 224 2 27 cML_o2 rIL_o2 780 40 78 9691206 340466168 = (10375637, 420633744) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 170 54 54 25 224 2 27 cML_o2 rIL_o2 780 40 38 10375637 420633744 = (10405822, 425115839) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 170 54 54 25 224 2 27 cML_o2 rIL_o2 780 38 0 10405822 425115839 = (10405822, 425115839) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 170 54 54 25 224 2 = (10405822, 425115839) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 54 + 224 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win6.lo win6.hi 1 (win6.ones 2) = true := by
  change rowCheck 2441 2650 1 ⟨125, 170, 54, 54, 25, 2, 67658⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win6.o3: S=138, D=188, w=59, t=59, u=28, g=3, A=6485
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912]
private theorem hMF_o3 : cFastB 59 59 28 247 59 59 = 928 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem hML_o3 : buildCMid 59 59 28 247 (nmin (188 + 1) 59) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 928 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 188 59 59 28 = (148016, 16024704, 5647054) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 138 59 59 28 80 109 0 = 749130 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 138 59 59 28 80 29 749130 = 5417824 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 138 59 59 28 29 0 5417824 = 5943739 := by decide +kernel
private theorem hTR_o3 : triRankFastB 138 188 59 59 28 = 5943739 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 188 59 59 28 247 3 30 cML_o3 rIL_o3 928 40 266 0 0 = (996401, 6987202) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 188 59 59 28 247 3 30 cML_o3 rIL_o3 928 40 226 996401 6987202 = (5729740, 69676448) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 188 59 59 28 247 3 30 cML_o3 rIL_o3 928 40 186 5729740 69676448 = (10153164, 243258959) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 188 59 59 28 247 3 30 cML_o3 rIL_o3 928 40 146 10153164 243258959 = (13111684, 473754759) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 188 59 59 28 247 3 30 cML_o3 rIL_o3 928 40 106 13111684 473754759 = (14587853, 645055969) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 188 59 59 28 247 3 30 cML_o3 rIL_o3 928 40 66 14587853 645055969 = (14853413, 684768418) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 188 59 59 28 247 3 30 cML_o3 rIL_o3 928 40 26 14853413 684768418 = (14853413, 684768418) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 188 59 59 28 247 3 30 cML_o3 rIL_o3 928 26 0 14853413 684768418 = (14853413, 684768418) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 188 59 59 28 247 3 = (14853413, 684768418) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 59 + 247 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win6.lo win6.hi 1 (win6.ones 3) = true := by
  change rowCheck 2441 2650 1 ⟨138, 188, 59, 59, 28, 3, 6485⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win6.o4: S=150, D=204, w=65, t=65, u=31, g=4, A=3518
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 655, 685, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117, 1119]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092]
private theorem hMF_o4 : cFastB 65 65 31 269 65 65 = 1120 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1120 = 33 := by decide +kernel
private theorem hML_o4 : buildCMid 65 65 31 269 (nmin (204 + 1) 65) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1120 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 204 65 65 31 = (193200, 22741040, 8122720) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 150 65 65 31 80 125 0 = 845818 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 150 65 65 31 80 45 845818 = 6601194 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 150 65 65 31 45 0 6601194 = 8424939 := by decide +kernel
private theorem hTR_o4 : triRankFastB 150 204 65 65 31 = 8424939 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 204 65 65 31 269 4 33 cML_o4 rIL_o4 1120 40 294 0 0 = (1085651, 8695188) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 204 65 65 31 269 4 33 cML_o4 rIL_o4 1120 40 254 1085651 8695188 = (6823691, 84386682) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 204 65 65 31 269 4 33 cML_o4 rIL_o4 1120 40 214 6823691 84386682 = (12915044, 302026650) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 204 65 65 31 269 4 33 cML_o4 rIL_o4 1120 40 174 12915044 302026650 = (17271084, 623119090) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 204 65 65 31 269 4 33 cML_o4 rIL_o4 1120 40 134 17271084 623119090 = (19835124, 911894730) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 204 65 65 31 269 4 33 cML_o4 rIL_o4 1120 40 94 19835124 911894730 = (20701119, 1040928195) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 204 65 65 31 269 4 33 cML_o4 rIL_o4 1120 40 54 20701119 1040928195 = (20736168, 1047289705) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 204 65 65 31 269 4 33 cML_o4 rIL_o4 1120 40 14 20736168 1047289705 = (20736168, 1047289705) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 204 65 65 31 269 4 33 cML_o4 rIL_o4 1120 14 0 20736168 1047289705 = (20736168, 1047289705) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 204 65 65 31 269 4 = (20736168, 1047289705) := by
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
private theorem row_o4_ok : rowCheck win6.lo win6.hi 1 (win6.ones 4) = true := by
  change rowCheck 2441 2650 1 ⟨150, 204, 65, 65, 31, 4, 3518⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win6.o5: S=163, D=221, w=71, t=71, u=33, g=5, A=2667
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 798, 830, 861, 891, 920, 948, 975, 1001, 1026, 1050, 1073, 1095, 1116, 1136, 1155, 1173, 1190, 1206, 1221, 1235, 1248, 1260, 1271, 1281, 1290, 1298, 1305, 1311, 1316, 1320, 1323, 1325]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324]
private theorem hMF_o5 : cFastB 71 71 33 292 71 71 = 1326 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1326 = 36 := by decide +kernel
private theorem hML_o5 : buildCMid 71 71 33 292 (nmin (221 + 1) 71) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1326 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 221 71 71 33 = (247299, 31568303, 11343318) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 163 71 71 33 80 142 0 = 944384 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 163 71 71 33 80 62 944384 = 7548461 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 163 71 71 33 62 0 7548461 = 11744790 := by decide +kernel
private theorem hTR_o5 : triRankFastB 163 221 71 71 33 = 11744790 := by
  apply triRankFastB_of_chunk
  rw [show 221 + 1 = 80 + 142 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 142 = 80 + 62 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 221 71 71 33 292 5 36 cML_o5 rIL_o5 1326 40 323 0 0 = (1180851, 10635063) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 221 71 71 33 292 5 36 cML_o5 rIL_o5 1326 40 283 1180851 10635063 = (7885913, 100922615) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 221 71 71 33 292 5 36 cML_o5 rIL_o5 1326 40 243 7885913 100922615 = (16017467, 366512296) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 221 71 71 33 292 5 36 cML_o5 rIL_o5 1326 40 203 16017467 366512296 = (22156046, 792926385) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 221 71 71 33 292 5 36 cML_o5 rIL_o5 1326 40 163 22156046 792926385 = (26173246, 1229879485) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 221 71 71 33 292 5 36 cML_o5 rIL_o5 1326 40 123 26173246 1229879485 = (28084737, 1510346456) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 221 71 71 33 292 5 36 cML_o5 rIL_o5 1326 40 83 28084737 1510346456 = (28403787, 1568019396) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 221 71 71 33 292 5 36 cML_o5 rIL_o5 1326 40 43 28403787 1568019396 = (28403787, 1568019396) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 221 71 71 33 292 5 36 cML_o5 rIL_o5 1326 40 3 28403787 1568019396 = (28403787, 1568019396) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 221 71 71 33 292 5 36 cML_o5 rIL_o5 1326 3 0 28403787 1568019396 = (28403787, 1568019396) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 221 71 71 33 292 5 = (28403787, 1568019396) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 71 + 292 = 40 + 323 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 323 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win6.lo win6.hi 1 (win6.ones 5) = true := by
  change rowCheck 2441 2650 1 ⟨163, 221, 71, 71, 33, 5, 2667⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win6.o6: S=166, D=226, w=72, t=72, u=33, g=6, A=7263
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 832, 864, 895, 925, 954, 982, 1009, 1035, 1060, 1084, 1107, 1129, 1150, 1170, 1189, 1207, 1224, 1240, 1255, 1269, 1282, 1294, 1305, 1315, 1324, 1332, 1339, 1345, 1350, 1354, 1357, 1359]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343]
private theorem hMF_o6 : cFastB 72 72 33 298 72 72 = 1360 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1360 = 36 := by decide +kernel
private theorem hML_o6 : buildCMid 72 72 33 298 (nmin (226 + 1) 72) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1360 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 226 72 72 33 = (259760, 33872500, 12075185) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 166 72 72 33 80 147 0 = 912296 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 166 72 72 33 80 67 912296 = 7502900 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 166 72 72 33 67 0 7502900 = 12510790 := by decide +kernel
private theorem hTR_o6 : triRankFastB 166 226 72 72 33 = 12510790 := by
  apply triRankFastB_of_chunk
  rw [show 226 + 1 = 80 + 147 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 147 = 80 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 226 72 72 33 298 6 36 cML_o6 rIL_o6 1360 40 330 0 0 = (1204651, 12053270) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 226 72 72 33 298 6 36 cML_o6 rIL_o6 1360 40 290 1204651 12053270 = (8105826, 111460656) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 226 72 72 33 298 6 36 cML_o6 rIL_o6 1360 40 250 8105826 111460656 = (16637040, 398744879) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 226 72 72 33 298 6 36 cML_o6 rIL_o6 1360 40 210 16637040 398744879 = (23117685, 856586146) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 226 72 72 33 298 6 36 cML_o6 rIL_o6 1360 40 170 23117685 856586146 = (27422525, 1330218106) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 226 72 72 33 298 6 36 cML_o6 rIL_o6 1360 40 130 27422525 1330218106 = (29560000, 1647050620) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 226 72 72 33 298 6 36 cML_o6 rIL_o6 1360 40 90 29560000 1647050620 = (29973150, 1722611742) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 226 72 72 33 298 6 36 cML_o6 rIL_o6 1360 40 50 29973150 1722611742 = (29973238, 1722631277) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 226 72 72 33 298 6 36 cML_o6 rIL_o6 1360 40 10 29973238 1722631277 = (29973238, 1722631277) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 226 72 72 33 298 6 36 cML_o6 rIL_o6 1360 10 0 29973238 1722631277 = (29973238, 1722631277) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 226 72 72 33 298 6 = (29973238, 1722631277) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 72 + 298 = 40 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 330 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win6.lo win6.hi 1 (win6.ones 6) = true := by
  change rowCheck 2441 2650 1 ⟨166, 226, 72, 72, 33, 6, 7263⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win6.o7: S=186, D=254, w=76, t=76, u=33, g=7, A=70505
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 867, 901, 935, 968, 1000, 1031, 1061, 1090, 1118, 1145, 1171, 1196, 1220, 1243, 1265, 1286, 1306, 1325, 1343, 1360, 1376, 1391, 1405, 1418, 1430, 1441, 1451, 1460, 1468, 1475, 1481, 1486, 1490, 1493, 1495]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476]
private theorem hMF_o7 : cFastB 76 76 33 330 76 76 = 1496 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1496 = 38 := by decide +kernel
private theorem hML_o7 : buildCMid 76 76 33 330 (nmin (254 + 1) 76) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1496 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 254 76 76 33 = (324632, 47203662, 15886959) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 186 76 76 33 80 175 0 = 786210 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 186 76 76 33 80 95 786210 = 7209306 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 186 76 76 33 80 15 7209306 = 17515216 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 186 76 76 33 15 0 17515216 = 17634556 := by decide +kernel
private theorem hTR_o7 : triRankFastB 186 254 76 76 33 = 17634556 := by
  apply triRankFastB_of_chunk
  rw [show 254 + 1 = 80 + 175 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 175 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 254 76 76 33 330 7 38 cML_o7 rIL_o7 1496 40 366 0 0 = (1365301, 15020724) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 254 76 76 33 330 7 38 cML_o7 rIL_o7 1496 40 326 1365301 15020724 = (9438712, 137274045) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 254 76 76 33 330 7 38 cML_o7 rIL_o7 1496 40 286 9438712 137274045 = (20458683, 495799487) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 254 76 76 33 330 7 38 cML_o7 rIL_o7 1496 40 246 20458683 495799487 = (29270814, 1101986245) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 254 76 76 33 330 7 38 cML_o7 rIL_o7 1496 40 206 29270814 1101986245 = (35690494, 1797927685) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 254 76 76 33 330 7 38 cML_o7 rIL_o7 1496 40 166 35690494 1797927685 = (39716574, 2392288325) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 254 76 76 33 330 7 38 cML_o7 rIL_o7 1496 40 126 39716574 2392288325 = (41405624, 2705173521) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 254 76 76 33 330 7 38 cML_o7 rIL_o7 1496 40 86 41405624 2705173521 = (41592184, 2746033749) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 254 76 76 33 330 7 38 cML_o7 rIL_o7 1496 40 46 41592184 2746033749 = (41592184, 2746033749) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 254 76 76 33 330 7 38 cML_o7 rIL_o7 1496 40 6 41592184 2746033749 = (41592184, 2746033749) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 254 76 76 33 330 7 38 cML_o7 rIL_o7 1496 6 0 41592184 2746033749 = (41592184, 2746033749) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 254 76 76 33 330 7 = (41592184, 2746033749) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 76 + 330 = 40 + 366 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 366 = 40 + 326 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 326 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win6.lo win6.hi 1 (win6.ones 7) = true := by
  change rowCheck 2441 2650 1 ⟨186, 254, 76, 76, 33, 7, 70505⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win6.o8: S=190, D=258, w=86, t=86, u=35, g=8, A=14213
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1026, 1062, 1098, 1134, 1170, 1206, 1242, 1277, 1311, 1344, 1376, 1407, 1437, 1466, 1494, 1521, 1547, 1572, 1596, 1619, 1641, 1662, 1682, 1701, 1719, 1736, 1752, 1767, 1781, 1794, 1806, 1817, 1827, 1836, 1844, 1851, 1857, 1862, 1866, 1869, 1871]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828]
private theorem hMF_o8 : cFastB 86 86 35 344 86 86 = 1872 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1872 = 43 := by decide +kernel
private theorem hML_o8 : buildCMid 86 86 35 344 (nmin (258 + 1) 86) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1872 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 258 86 86 35 = (404352, 60543132, 22161288) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 190 86 86 35 80 179 0 = 1185930 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 190 86 86 35 80 99 1185930 = 9345774 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 190 86 86 35 80 19 9345774 = 21950297 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 190 86 86 35 19 0 21950297 = 22185042 := by decide +kernel
private theorem hTR_o8 : triRankFastB 190 258 86 86 35 = 22185042 := by
  apply triRankFastB_of_chunk
  rw [show 258 + 1 = 80 + 179 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 179 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 258 86 86 35 344 8 43 cML_o8 rIL_o8 1872 40 390 0 0 = (1383151, 16599742) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 258 86 86 35 344 8 43 cML_o8 rIL_o8 1872 40 350 1383151 16599742 = (9642161, 148913021) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 258 86 86 35 344 8 43 cML_o8 rIL_o8 1872 40 310 9642161 148913021 = (23589887, 540808783) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 258 86 86 35 344 8 43 cML_o8 rIL_o8 1872 40 270 23589887 540808783 = (35168354, 1242294800) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 258 86 86 35 344 8 43 cML_o8 rIL_o8 1872 40 230 35168354 1242294800 = (43774994, 2101880960) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 258 86 86 35 344 8 43 cML_o8 rIL_o8 1872 40 190 43774994 2101880960 = (49386434, 2883227120) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 258 86 86 35 344 8 43 cML_o8 rIL_o8 1872 40 150 49386434 2883227120 = (52044444, 3354942709) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 258 86 86 35 344 8 43 cML_o8 rIL_o8 1872 40 110 52044444 3354942709 = (52528674, 3458109397) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 258 86 86 35 344 8 43 cML_o8 rIL_o8 1872 40 70 52528674 3458109397 = (52528718, 3458120599) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 258 86 86 35 344 8 43 cML_o8 rIL_o8 1872 40 30 52528718 3458120599 = (52528718, 3458120599) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 258 86 86 35 344 8 43 cML_o8 rIL_o8 1872 30 0 52528718 3458120599 = (52528718, 3458120599) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 258 86 86 35 344 8 = (52528718, 3458120599) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 86 + 344 = 40 + 390 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 390 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win6.lo win6.hi 1 (win6.ones 8) = true := by
  change rowCheck 2441 2650 1 ⟨190, 258, 86, 86, 35, 8, 14213⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win6.o9: S=150, D=203, w=66, t=66, u=31, g=1, A=590
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 687, 717, 746, 774, 801, 827, 852, 876, 899, 921, 942, 962, 981, 999, 1016, 1032, 1047, 1061, 1074, 1086, 1097, 1107, 1116, 1124, 1131, 1137, 1142, 1146, 1149, 1151]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119]
private theorem hMF_o9 : cFastB 66 66 31 269 66 66 = 1152 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1152 = 33 := by decide +kernel
private theorem hML_o9 : buildCMid 66 66 31 269 (nmin (203 + 1) 66) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1152 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 203 66 66 31 = (196992, 23133792, 8398608) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 150 66 66 31 80 124 0 = 916972 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 150 66 66 31 80 44 916972 = 6882655 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 150 66 66 31 44 0 6882655 = 8617101 := by decide +kernel
private theorem hTR_o9 : triRankFastB 150 203 66 66 31 = 8617101 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 203 66 66 31 269 1 33 cML_o9 rIL_o9 1152 40 295 0 0 = (1097551, 5497413) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 203 66 66 31 269 1 33 cML_o9 rIL_o9 1152 40 255 1097551 5497413 = (6986463, 63134478) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 203 66 66 31 269 1 33 cML_o9 rIL_o9 1152 40 215 6986463 63134478 = (13512677, 250866201) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 203 66 66 31 269 1 33 cML_o9 rIL_o9 1152 40 175 13512677 250866201 = (18324600, 563725386) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 203 66 66 31 269 1 33 cML_o9 rIL_o9 1152 40 135 18324600 563725386 = (21293560, 872620106) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 203 66 66 31 269 1 33 cML_o9 rIL_o9 1152 40 95 21293560 872620106 = (22475826, 1039325331) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 203 66 66 31 269 1 33 cML_o9 rIL_o9 1152 40 55 22475826 1039325331 = (22575848, 1056665229) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 203 66 66 31 269 1 33 cML_o9 rIL_o9 1152 40 15 22575848 1056665229 = (22575848, 1056665229) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 203 66 66 31 269 1 33 cML_o9 rIL_o9 1152 15 0 22575848 1056665229 = (22575848, 1056665229) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 203 66 66 31 269 1 = (22575848, 1056665229) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 66 + 269 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win6.lo win6.hi 1 (win6.ones 9) = true := by
  change rowCheck 2441 2650 1 ⟨150, 203, 66, 66, 31, 1, 590⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win6.h0: S=42, D=57, w=17, t=17, u=8, g=1, A=78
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
  change rowCheck 2441 2650 2 ⟨42, 57, 17, 17, 8, 1, 78⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win6.h1: S=114, D=155, w=49, t=49, u=23, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 395, 417, 438, 458, 477, 495, 512, 528, 543, 557, 570, 582, 593, 603, 612, 620, 627, 633, 638, 642, 645, 647]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632]
private theorem hMF_h1 : cFastB 49 49 23 204 49 49 = 648 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 648 = 25 := by decide +kernel
private theorem hML_h1 : buildCMid 49 49 23 204 (nmin (155 + 1) 49) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 648 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 155 49 49 23 = (85212, 7612596, 2694820) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 114 49 49 23 80 76 0 = 654962 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 114 49 49 23 76 0 654962 = 2834619 := by decide +kernel
private theorem hTR_h1 : triRankFastB 114 155 49 49 23 = 2834619 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 155 49 49 23 204 15 25 cML_h1 rIL_h1 648 40 213 0 0 = (728651, 13864009) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 155 49 49 23 204 15 25 cML_h1 rIL_h1 648 40 173 728651 13864009 = (3195276, 92673477) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 155 49 49 23 204 15 25 cML_h1 rIL_h1 648 40 133 3195276 92673477 = (4763756, 201174357) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 155 49 49 23 204 15 25 cML_h1 rIL_h1 648 40 93 4763756 201174357 = (5305421, 258567100) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 155 49 49 23 204 15 25 cML_h1 rIL_h1 648 40 53 5305421 258567100 = (5315240, 259932114) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 155 49 49 23 204 15 25 cML_h1 rIL_h1 648 40 13 5315240 259932114 = (5315240, 259932114) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 155 49 49 23 204 15 25 cML_h1 rIL_h1 648 13 0 5315240 259932114 = (5315240, 259932114) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 155 49 49 23 204 15 = (5315240, 259932114) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 49 + 204 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win6.lo win6.hi 2 (win6.h1) = true := by
  change rowCheck 2441 2650 2 ⟨114, 155, 49, 49, 23, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win6_ok : windowCheck win6 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
