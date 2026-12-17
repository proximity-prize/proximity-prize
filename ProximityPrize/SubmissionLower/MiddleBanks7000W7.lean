import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win7.o0: S=100, D=136, w=43, t=43, u=20, g=0, A=107689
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
private theorem row_o0_ok : rowCheck win7.lo win7.hi 1 (win7.ones 0) = true := by
  change rowCheck 2801 3050 1 ⟨100, 136, 43, 43, 20, 0, 107689⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win7.o1: S=113, D=154, w=49, t=48, u=23, g=1, A=25598
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 395, 417, 438, 458, 477, 495, 512, 528, 543, 557, 570, 582, 593, 603, 612, 620, 627, 633, 638, 642, 645]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622]
private theorem hMF_o1 : cFastB 49 48 23 203 48 49 = 647 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 647 = 25 := by decide +kernel
private theorem hML_o1 : buildCMid 49 48 23 203 (nmin (154 + 1) 48) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 647 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 154 49 48 23 = (84458, 7501397, 2668598) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 113 49 48 23 80 75 0 = 653606 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 113 49 48 23 75 0 653606 = 2773928 := by decide +kernel
private theorem hTR_o1 : triRankFastB 113 154 49 48 23 = 2773928 := by
  apply triRankFastB_of_chunk
  rw [show 154 + 1 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 154 49 48 23 203 1 25 cML_o1 rIL_o1 647 40 212 0 0 = (806001, 4047552) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 154 49 48 23 203 1 25 cML_o1 rIL_o1 647 40 172 806001 4047552 = (3714080, 43644769) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 154 49 48 23 203 1 25 cML_o1 rIL_o1 647 40 132 3714080 43644769 = (5890414, 140916383) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 154 49 48 23 203 1 25 cML_o1 rIL_o1 647 40 92 5890414 140916383 = (7033029, 235761273) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 154 49 48 23 203 1 25 cML_o1 rIL_o1 647 40 52 7033029 235761273 = (7266829, 262987723) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 154 49 48 23 203 1 25 cML_o1 rIL_o1 647 40 12 7266829 262987723 = (7266829, 262987723) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 154 49 48 23 203 1 25 cML_o1 rIL_o1 647 12 0 7266829 262987723 = (7266829, 262987723) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 154 49 48 23 203 1 = (7266829, 262987723) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 49 + 203 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win7.lo win7.hi 1 (win7.ones 1) = true := by
  change rowCheck 2801 3050 1 ⟨113, 154, 49, 48, 23, 1, 25598⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win7.o2: S=127, D=173, w=54, t=54, u=24, g=2, A=12903
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 499, 522, 544, 565, 585, 604, 622, 639, 655, 670, 684, 697, 709, 720, 730, 739, 747, 754, 760, 765, 769, 772, 774]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747]
private theorem hMF_o2 : cFastB 54 54 24 227 54 54 = 775 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 775 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 54 54 24 227 (nmin (173 + 1) 54) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 775 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 173 54 54 24 = (113925, 11341350, 3958575) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 127 54 54 24 80 94 0 = 683856 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 127 54 54 24 80 14 683856 = 4151835 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 127 54 54 24 14 0 4151835 = 4217495 := by decide +kernel
private theorem hTR_o2 : triRankFastB 127 173 54 54 24 = 4217495 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 173 54 54 24 227 2 27 cML_o2 rIL_o2 775 40 241 0 0 = (913101, 5493255) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 173 54 54 24 227 2 27 cML_o2 rIL_o2 775 40 201 913101 5493255 = (4736248, 56742486) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 173 54 54 24 227 2 27 cML_o2 rIL_o2 775 40 161 4736248 56742486 = (7945137, 191949523) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 173 54 54 24 227 2 27 cML_o2 rIL_o2 775 40 121 7945137 191949523 = (9920597, 351841483) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 173 54 54 24 227 2 27 cML_o2 rIL_o2 775 40 81 9920597 351841483 = (10679787, 441216486) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 173 54 54 24 227 2 27 cML_o2 rIL_o2 775 40 41 10679787 441216486 = (10724535, 447888731) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 173 54 54 24 227 2 27 cML_o2 rIL_o2 775 40 1 10724535 447888731 = (10724535, 447888731) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 173 54 54 24 227 2 27 cML_o2 rIL_o2 775 1 0 10724535 447888731 = (10724535, 447888731) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 173 54 54 24 227 2 = (10724535, 447888731) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 54 + 227 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win7.lo win7.hi 1 (win7.ones 2) = true := by
  change rowCheck 2801 3050 1 ⟨127, 173, 54, 54, 24, 2, 12903⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win7.o3: S=137, D=186, w=60, t=60, u=27, g=3, A=9870
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943]
private theorem hMF_o3 : cFastB 60 60 27 246 60 60 = 952 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_o3 : buildCMid 60 60 27 246 (nmin (186 + 1) 60) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 952 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 186 60 60 27 = (149464, 16065238, 5774258) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 137 60 60 27 80 107 0 = 809347 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 137 60 60 27 80 27 809347 = 5528436 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 137 60 60 27 27 0 5528436 = 5957781 := by decide +kernel
private theorem hTR_o3 : triRankFastB 137 186 60 60 27 = 5957781 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 186 60 60 27 246 3 30 cML_o3 rIL_o3 952 40 266 0 0 = (984501, 6904224) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 186 60 60 27 246 3 30 cML_o3 rIL_o3 952 40 226 984501 6904224 = (5718394, 68807217) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 186 60 60 27 246 3 30 cML_o3 rIL_o3 952 40 186 5718394 68807217 = (10194718, 240611522) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 186 60 60 27 246 3 30 cML_o3 rIL_o3 952 40 146 10194718 240611522 = (13172958, 469552202) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 186 60 60 27 246 3 30 cML_o3 rIL_o3 952 40 106 13172958 469552202 = (14631853, 637214010) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 186 60 60 27 246 3 30 cML_o3 rIL_o3 952 40 66 14631853 637214010 = (14878511, 673792792) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 186 60 60 27 246 3 30 cML_o3 rIL_o3 952 40 26 14878511 673792792 = (14878511, 673792792) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 186 60 60 27 246 3 30 cML_o3 rIL_o3 952 26 0 14878511 673792792 = (14878511, 673792792) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 186 60 60 27 246 3 = (14878511, 673792792) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 60 + 246 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win7.lo win7.hi 1 (win7.ones 3) = true := by
  change rowCheck 2801 3050 1 ⟨137, 186, 60, 60, 27, 3, 9870⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win7.o4: S=146, D=198, w=64, t=64, u=29, g=4, A=73535
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 674, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059]
private theorem hMF_o4 : cFastB 64 64 29 262 64 64 = 1080 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem hML_o4 : buildCMid 64 64 29 262 (nmin (198 + 1) 64) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1080 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 198 64 64 29 = (180360, 20642670, 7438615) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 146 64 64 29 80 119 0 = 866779 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 146 64 64 29 80 39 866779 = 6433685 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 146 64 64 29 39 0 6433685 = 7667000 := by decide +kernel
private theorem hTR_o4 : triRankFastB 146 198 64 64 29 = 7667000 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 198 64 64 29 262 4 32 cML_o4 rIL_o4 1080 40 286 0 0 = (1049951, 8410554) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 198 64 64 29 262 4 32 cML_o4 rIL_o4 1080 40 246 1049951 8410554 = (6480599, 81248974) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 198 64 64 29 262 4 32 cML_o4 rIL_o4 1080 40 206 6480599 81248974 = (12070024, 286646202) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 198 64 64 29 262 4 32 cML_o4 rIL_o4 1080 40 166 12070024 286646202 = (15977744, 579319362) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 198 64 64 29 262 4 32 cML_o4 rIL_o4 1080 40 126 15977744 579319362 = (18157545, 826925218) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 198 64 64 29 262 4 32 cML_o4 rIL_o4 1080 40 86 18157545 826925218 = (18765615, 917639017) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 198 64 64 29 262 4 32 cML_o4 rIL_o4 1080 40 46 18765615 917639017 = (18773966, 919164503) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 198 64 64 29 262 4 32 cML_o4 rIL_o4 1080 40 6 18773966 919164503 = (18773966, 919164503) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 198 64 64 29 262 4 32 cML_o4 rIL_o4 1080 6 0 18773966 919164503 = (18773966, 919164503) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 198 64 64 29 262 4 = (18773966, 919164503) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 64 + 262 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win7.lo win7.hi 1 (win7.ones 4) = true := by
  change rowCheck 2801 3050 1 ⟨146, 198, 64, 64, 29, 4, 73535⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win7.o5: S=160, D=218, w=69, t=69, u=31, g=5, A=9675
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 752, 783, 813, 842, 870, 897, 923, 948, 972, 995, 1017, 1038, 1058, 1077, 1095, 1112, 1128, 1143, 1157, 1170, 1182, 1193, 1203, 1212, 1220, 1227, 1233, 1238, 1242, 1245, 1247]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215]
private theorem hMF_o5 : cFastB 69 69 31 287 69 69 = 1248 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1248 = 35 := by decide +kernel
private theorem hML_o5 : buildCMid 69 69 31 287 (nmin (218 + 1) 69) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1248 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 218 69 69 31 = (230256, 28937584, 10241696) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 160 69 69 31 80 139 0 = 860191 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 160 69 69 31 80 59 860191 = 7060830 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 160 69 69 31 59 0 7060830 = 10692811 := by decide +kernel
private theorem hTR_o5 : triRankFastB 160 218 69 69 31 = 10692811 := by
  apply triRankFastB_of_chunk
  rw [show 218 + 1 = 80 + 139 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 139 = 80 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 218 69 69 31 287 5 35 cML_o5 rIL_o5 1248 40 316 0 0 = (1163001, 10474896) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 218 69 69 31 287 5 35 cML_o5 rIL_o5 1248 40 276 1163001 10474896 = (7624095, 99158558) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 218 69 69 31 287 5 35 cML_o5 rIL_o5 1248 40 236 7624095 99158558 = (15086470, 355913793) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 218 69 69 31 287 5 35 cML_o5 rIL_o5 1248 40 196 15086470 355913793 = (20644975, 755147180) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 218 69 69 31 287 5 35 cML_o5 rIL_o5 1248 40 156 20644975 755147180 = (24206695, 1150779100) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 218 69 69 31 287 5 35 cML_o5 rIL_o5 1248 40 116 24206695 1150779100 = (25795975, 1387214587) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 218 69 69 31 287 5 35 cML_o5 rIL_o5 1248 40 76 25795975 1387214587 = (26002168, 1424767699) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 218 69 69 31 287 5 35 cML_o5 rIL_o5 1248 40 36 26002168 1424767699 = (26002168, 1424767699) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 218 69 69 31 287 5 35 cML_o5 rIL_o5 1248 36 0 26002168 1424767699 = (26002168, 1424767699) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 218 69 69 31 287 5 = (26002168, 1424767699) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 69 + 287 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win7.lo win7.hi 1 (win7.ones 5) = true := by
  change rowCheck 2801 3050 1 ⟨160, 218, 69, 69, 31, 5, 9675⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win7.o6: S=168, D=229, w=73, t=73, u=32, g=6, A=61686
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 890, 921, 951, 980, 1008, 1035, 1061, 1086, 1110, 1133, 1155, 1176, 1196, 1215, 1233, 1250, 1266, 1281, 1295, 1308, 1320, 1331, 1341, 1350, 1358, 1365, 1371, 1376, 1380, 1383, 1385]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381]
private theorem hMF_o6 : cFastB 73 73 32 302 73 73 = 1386 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1386 = 37 := by decide +kernel
private theorem hML_o6 : buildCMid 73 73 32 302 (nmin (229 + 1) 73) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1386 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 229 73 73 32 = (268191, 35437710, 12592833) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 168 73 73 32 80 150 0 = 909636 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 168 73 73 32 80 70 909636 = 7533239 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 168 73 73 32 70 0 7533239 = 13050032 := by decide +kernel
private theorem hTR_o6 : triRankFastB 168 229 73 73 32 = 13050032 := by
  apply triRankFastB_of_chunk
  rw [show 229 + 1 = 80 + 150 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 150 = 80 + 70 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 229 73 73 32 302 6 37 cML_o6 rIL_o6 1386 40 335 0 0 = (1222501, 12231287) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 229 73 73 32 302 6 37 cML_o6 rIL_o6 1386 40 295 1222501 12231287 = (8262658, 113282946) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 229 73 73 32 302 6 37 cML_o6 rIL_o6 1386 40 255 8262658 113282946 = (17131717, 406669476) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 229 73 73 32 302 6 37 cML_o6 rIL_o6 1386 40 215 17131717 406669476 = (23926912, 880667848) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 229 73 73 32 302 6 37 cML_o6 rIL_o6 1386 40 175 23926912 880667848 = (28504872, 1380461788) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 229 73 73 32 302 6 37 cML_o6 rIL_o6 1386 40 135 28504872 1380461788 = (30869957, 1729484715) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 229 73 73 32 302 6 37 cML_o6 rIL_o6 1386 40 95 30869957 1729484715 = (31397017, 1825852556) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 229 73 73 32 302 6 37 cML_o6 rIL_o6 1386 40 55 31397017 1825852556 = (31398428, 1826162333) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 229 73 73 32 302 6 37 cML_o6 rIL_o6 1386 40 15 31398428 1826162333 = (31398428, 1826162333) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 229 73 73 32 302 6 37 cML_o6 rIL_o6 1386 15 0 31398428 1826162333 = (31398428, 1826162333) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 229 73 73 32 302 6 = (31398428, 1826162333) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 73 + 302 = 40 + 335 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 335 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win7.lo win7.hi 1 (win7.ones 6) = true := by
  change rowCheck 2801 3050 1 ⟨168, 229, 73, 73, 32, 6, 61686⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win7.o7: S=182, D=248, w=78, t=78, u=34, g=7, A=14342
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 910, 945, 980, 1014, 1047, 1079, 1110, 1140, 1169, 1197, 1224, 1250, 1275, 1299, 1322, 1344, 1365, 1385, 1404, 1422, 1439, 1455, 1470, 1484, 1497, 1509, 1520, 1530, 1539, 1547, 1554, 1560, 1565, 1569, 1572, 1574]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556]
private theorem hMF_o7 : cFastB 78 78 34 326 78 78 = 1575 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1575 = 39 := by decide +kernel
private theorem hML_o7 : buildCMid 78 78 34 326 (nmin (248 + 1) 78) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1575 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 248 78 78 34 = (330750, 47249475, 16596300) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 182 78 78 34 80 169 0 = 930870 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 182 78 78 34 80 89 930870 = 7932830 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 182 78 78 34 80 9 7932830 = 17448815 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 182 78 78 34 9 0 17448815 = 17477855 := by decide +kernel
private theorem hTR_o7 : triRankFastB 182 248 78 78 34 = 17477855 := by
  apply triRankFastB_of_chunk
  rw [show 248 + 1 = 80 + 169 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 169 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 248 78 78 34 326 7 39 cML_o7 rIL_o7 1575 40 364 0 0 = (1329601, 14628990) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 248 78 78 34 326 7 39 cML_o7 rIL_o7 1575 40 324 1329601 14628990 = (9218811, 133440248) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 248 78 78 34 326 7 39 cML_o7 rIL_o7 1575 40 284 9218811 133440248 = (20476176, 483083279) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 248 78 78 34 326 7 39 cML_o7 rIL_o7 1575 40 244 20476176 483083279 = (29453489, 1080268355) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 248 78 78 34 326 7 39 cML_o7 rIL_o7 1575 40 204 29453489 1080268355 = (35913829, 1765492615) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 248 78 78 34 326 7 39 cML_o7 rIL_o7 1575 40 164 35913829 1765492615 = (39854169, 2337544075) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 248 78 78 34 326 7 39 cML_o7 rIL_o7 1575 40 124 39854169 2337544075 = (41378179, 2615706447) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 248 78 78 34 326 7 39 cML_o7 rIL_o7 1575 40 84 41378179 2615706447 = (41506937, 2643547306) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 248 78 78 34 326 7 39 cML_o7 rIL_o7 1575 40 44 41506937 2643547306 = (41506937, 2643547306) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 248 78 78 34 326 7 39 cML_o7 rIL_o7 1575 40 4 41506937 2643547306 = (41506937, 2643547306) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 248 78 78 34 326 7 39 cML_o7 rIL_o7 1575 4 0 41506937 2643547306 = (41506937, 2643547306) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 248 78 78 34 326 7 = (41506937, 2643547306) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 78 + 326 = 40 + 364 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 364 = 40 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 324 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win7.lo win7.hi 1 (win7.ones 7) = true := by
  change rowCheck 2801 3050 1 ⟨182, 248, 78, 78, 34, 7, 14342⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win7.o8: S=190, D=259, w=83, t=83, u=35, g=8, A=99003
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1026, 1062, 1098, 1134, 1169, 1203, 1236, 1268, 1299, 1329, 1358, 1386, 1413, 1439, 1464, 1488, 1511, 1533, 1554, 1574, 1593, 1611, 1628, 1644, 1659, 1673, 1686, 1698, 1709, 1719, 1728, 1736, 1743, 1749, 1754, 1758, 1761, 1763]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741]
private theorem hMF_o8 : cFastB 83 83 35 342 83 83 = 1764 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1764 = 42 := by decide +kernel
private theorem hML_o8 : buildCMid 83 83 35 342 (nmin (259 + 1) 83) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1764 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 259 83 83 35 = (385434, 57639876, 20499696) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 190 83 83 35 80 180 0 = 1018970 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 190 83 83 35 80 100 1018970 = 8550000 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 190 83 83 35 80 20 8550000 = 20908409 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 190 83 83 35 20 0 20908409 = 21179064 := by decide +kernel
private theorem hTR_o8 : triRankFastB 190 259 83 83 35 = 21179064 := by
  apply triRankFastB_of_chunk
  rw [show 259 + 1 = 80 + 180 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 180 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 259 83 83 35 342 8 42 cML_o8 rIL_o8 1764 40 385 0 0 = (1389101, 16670981) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 259 83 83 35 342 8 42 cML_o8 rIL_o8 1764 40 345 1389101 16670981 = (9687191, 149603010) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 259 83 83 35 342 8 42 cML_o8 rIL_o8 1764 40 305 9687191 149603010 = (22982498, 541558590) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 259 83 83 35 342 8 42 cML_o8 rIL_o8 1764 40 265 22982498 541558590 = (33863168, 1231965675) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 259 83 83 35 342 8 42 cML_o8 rIL_o8 1764 40 225 33863168 1231965675 = (41932448, 2062578755) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 259 83 83 35 342 8 42 cML_o8 rIL_o8 1764 40 185 41932448 2062578755 = (47179328, 2809143835) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 259 83 83 35 342 8 42 cML_o8 rIL_o8 1764 40 145 47179328 2809143835 = (49640698, 3253251906) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 259 83 83 35 342 8 42 cML_o8 rIL_o8 1764 40 105 49640698 3253251906 = (50064738, 3344681333) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 259 83 83 35 342 8 42 cML_o8 rIL_o8 1764 40 65 50064738 3344681333 = (50064738, 3344681333) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 259 83 83 35 342 8 42 cML_o8 rIL_o8 1764 40 25 50064738 3344681333 = (50064738, 3344681333) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 259 83 83 35 342 8 42 cML_o8 rIL_o8 1764 25 0 50064738 3344681333 = (50064738, 3344681333) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 259 83 83 35 342 8 = (50064738, 3344681333) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 83 + 342 = 40 + 385 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 385 = 40 + 345 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 345 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win7.lo win7.hi 1 (win7.ones 8) = true := by
  change rowCheck 2801 3050 1 ⟨190, 259, 83, 83, 35, 8, 99003⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win7.o9: S=159, D=219, w=73, t=72, u=32, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 890, 921, 951, 980, 1008, 1035, 1061, 1086, 1110, 1133, 1155, 1176, 1196, 1215, 1233, 1250, 1266, 1281, 1295, 1308, 1320, 1331, 1341, 1350, 1358, 1365, 1371, 1376, 1380, 1383]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366]
private theorem hMF_o9 : cFastB 73 72 32 292 72 73 = 1385 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1385 = 37 := by decide +kernel
private theorem hML_o9 : buildCMid 73 72 32 292 (nmin (219 + 1) 72) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1385 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 219 73 72 32 = (254184, 32304678, 11914292) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 159 73 72 32 80 140 0 = 943633 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 159 73 72 32 80 60 943633 = 7622498 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 159 73 72 32 60 0 7622498 = 11454347 := by decide +kernel
private theorem hTR_o9 : triRankFastB 159 219 73 72 32 = 11454347 := by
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
private theorem row_o9_ok : rowCheck win7.lo win7.hi 1 (win7.ones 9) = true := by
  change rowCheck 2801 3050 1 ⟨159, 219, 73, 72, 32, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win7.h0: S=39, D=53, w=16, t=16, u=8, g=1, A=69
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 53, 60, 66, 71, 75, 78, 80]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem hMF_h0 : cFastB 16 16 8 69 16 16 = 81 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 81 = 9 := by decide +kernel
private theorem hML_h0 : buildCMid 16 16 8 69 (nmin (53 + 1) 16) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 81 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 53 16 16 8 = (3726, 113103, 38112) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 39 16 16 8 54 0 0 = 43415 := by decide +kernel
private theorem hTR_h0 : triRankFastB 39 53 16 16 8 = 43415 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 53 16 16 8 69 1 9 cML_h0 rIL_h0 81 40 45 0 0 = (84618, 810549) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 53 16 16 8 69 1 9 cML_h0 rIL_h0 81 40 5 84618 810549 = (104156, 1434773) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 53 16 16 8 69 1 9 cML_h0 rIL_h0 81 5 0 104156 1434773 = (104156, 1434773) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 53 16 16 8 69 1 = (104156, 1434773) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 16 + 69 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win7.lo win7.hi 2 (win7.h0) = true := by
  change rowCheck 2801 3050 2 ⟨39, 53, 16, 16, 8, 1, 69⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win7.h1: S=111, D=151, w=48, t=48, u=22, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601]
private theorem hMF_h1 : cFastB 48 48 22 199 48 48 = 621 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_h1 : buildCMid 48 48 22 199 (nmin (151 + 1) 48) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 621 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 151 48 48 22 = (79488, 6922701, 2458010) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 111 48 48 22 80 72 0 = 645484 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 111 48 48 22 72 0 645484 = 2570950 := by decide +kernel
private theorem hTR_h1 : triRankFastB 111 151 48 48 22 = 2570950 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 151 48 48 22 199 15 24 cML_h1 rIL_h1 621 40 207 0 0 = (704851, 13412453) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 151 48 48 22 199 15 24 cML_h1 rIL_h1 621 40 167 704851 13412453 = (2985471, 87616471) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 151 48 48 22 199 15 24 cML_h1 rIL_h1 621 40 127 2985471 87616471 = (4376731, 185045491) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 151 48 48 22 199 15 24 cML_h1 rIL_h1 621 40 87 4376731 185045491 = (4794917, 229383811) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 151 48 48 22 199 15 24 cML_h1 rIL_h1 621 40 47 4794917 229383811 = (4797167, 229699591) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 151 48 48 22 199 15 24 cML_h1 rIL_h1 621 40 7 4797167 229699591 = (4797167, 229699591) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 151 48 48 22 199 15 24 cML_h1 rIL_h1 621 7 0 4797167 229699591 = (4797167, 229699591) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 151 48 48 22 199 15 = (4797167, 229699591) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 48 + 199 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win7.lo win7.hi 2 (win7.h1) = true := by
  change rowCheck 2801 3050 2 ⟨111, 151, 48, 48, 22, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win7_ok : windowCheck win7 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
