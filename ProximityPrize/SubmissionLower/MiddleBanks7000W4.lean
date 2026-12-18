import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win4.o0: S=105, D=143, w=45, t=45, u=20, g=0, A=220493
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543, 545]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529]
private theorem hMF_o0 : cFastB 45 45 20 188 45 45 = 546 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 546 = 23 := by decide +kernel
private theorem hML_o0 : buildCMid 45 45 20 188 (nmin (143 + 1) 45) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 546 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 143 45 45 20 = (66339, 5464186, 1918175) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 105 45 45 20 80 64 0 = 595365 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 105 45 45 20 64 0 595365 = 2031264 := by decide +kernel
private theorem hTR_o0 : triRankFastB 105 143 45 45 20 = 2031264 := by
  apply triRankFastB_of_chunk
  rw [show 143 + 1 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 193 0 0 = (746501, 3005161) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 153 746501 3005161 = (3060967, 34841203) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 113 3060967 34841203 = (4658632, 108876328) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 73 4658632 108876328 = (5385152, 169872716) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 33 5385152 169872716 = (5463356, 178882071) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 33 0 5463356 178882071 = (5463356, 178882071) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 143 45 45 20 188 0 = (5463356, 178882071) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 45 + 188 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win4.lo win4.hi 1 (win4.ones 0) = true := by
  change rowCheck 1321 1430 1 ⟨105, 143, 45, 45, 20, 0, 220493⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win4.o1: S=112, D=152, w=48, t=48, u=21, g=1, A=20298
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 406, 426, 445, 463, 480, 496, 511, 525, 538, 550, 561, 571, 580, 588, 595, 601, 606, 610, 613, 615]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597]
private theorem hMF_o1 : cFastB 48 48 21 200 48 48 = 616 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 616 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 48 48 21 200 (nmin (152 + 1) 48) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 616 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 152 48 48 21 = (79464, 6960338, 2448061) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 112 48 48 21 80 73 0 = 640299 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 112 48 48 21 73 0 640299 = 2604728 := by decide +kernel
private theorem hTR_o1 : triRankFastB 112 152 48 48 21 = 2604728 := by
  apply triRankFastB_of_chunk
  rw [show 152 + 1 = 80 + 73 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 152 48 48 21 200 1 24 cML_o1 rIL_o1 616 40 208 0 0 = (794101, 3988374) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 152 48 48 21 200 1 24 cML_o1 rIL_o1 616 40 168 794101 3988374 = (3535820, 42684320) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 152 48 48 21 200 1 24 cML_o1 rIL_o1 616 40 128 3535820 42684320 = (5538985, 134651031) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 152 48 48 21 200 1 24 cML_o1 rIL_o1 616 40 88 5538985 134651031 = (6557709, 220335017) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 152 48 48 21 200 1 24 cML_o1 rIL_o1 616 40 48 6557709 220335017 = (6738646, 241498676) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 152 48 48 21 200 1 24 cML_o1 rIL_o1 616 40 8 6738646 241498676 = (6738646, 241498676) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 152 48 48 21 200 1 24 cML_o1 rIL_o1 616 8 0 6738646 241498676 = (6738646, 241498676) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 152 48 48 21 200 1 = (6738646, 241498676) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 48 + 200 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win4.lo win4.hi 1 (win4.ones 1) = true := by
  change rowCheck 1321 1430 1 ⟨112, 152, 48, 48, 21, 1, 20298⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win4.o2: S=119, D=162, w=50, t=50, u=25, g=2, A=10594
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 376, 400, 423, 445, 466, 486, 505, 523, 540, 556, 571, 585, 598, 610, 621, 631, 640, 648, 655, 661, 666, 670, 673, 675]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667]
private theorem hMF_o2 : cFastB 50 50 25 212 50 50 = 676 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 676 = 26 := by decide +kernel
private theorem hML_o2 : buildCMid 50 50 25 212 (nmin (162 + 1) 50) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 676 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 162 50 50 25 = (93288, 8684403, 3018600) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 119 50 50 25 80 83 0 = 639495 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 119 50 50 25 80 3 639495 = 3245249 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 119 50 50 25 3 0 3245249 = 3246424 := by decide +kernel
private theorem hTR_o2 : triRankFastB 119 162 50 50 25 = 3246424 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 162 50 50 25 212 2 26 cML_o2 rIL_o2 676 40 222 0 0 = (847651, 5102326) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 162 50 50 25 212 2 26 cML_o2 rIL_o2 676 40 182 847651 5102326 = (4025441, 51709184) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 162 50 50 25 212 2 26 cML_o2 rIL_o2 676 40 142 4025441 51709184 = (6466200, 164287650) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 162 50 50 25 212 2 26 cML_o2 rIL_o2 676 40 102 6466200 164287650 = (7826760, 279590050) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 162 50 50 25 212 2 26 cML_o2 rIL_o2 676 40 62 7826760 279590050 = (8183469, 322210484) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 162 50 50 25 212 2 26 cML_o2 rIL_o2 676 40 22 8183469 322210484 = (8185131, 322463635) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 162 50 50 25 212 2 26 cML_o2 rIL_o2 676 22 0 8185131 322463635 = (8185131, 322463635) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 162 50 50 25 212 2 = (8185131, 322463635) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 50 + 212 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win4.lo win4.hi 1 (win4.ones 2) = true := by
  change rowCheck 1321 1430 1 ⟨119, 162, 50, 50, 25, 2, 10594⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win4.o3: S=132, D=179, w=57, t=57, u=28, g=3, A=888
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 492, 519, 545, 570, 594, 617, 639, 660, 680, 699, 717, 734, 750, 765, 779, 792, 804, 815, 825, 834, 842, 849, 855, 860, 864, 867, 869]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852]
private theorem hMF_o3 : cFastB 57 57 28 236 57 57 = 870 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 870 = 29 := by decide +kernel
private theorem hML_o3 : buildCMid 57 57 28 236 (nmin (179 + 1) 57) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 870 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 179 57 57 28 = (131805, 13611730, 4860545) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 132 57 57 28 80 100 0 = 767428 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 132 57 57 28 80 20 767428 = 4901409 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 132 57 57 28 20 0 4901409 = 5082744 := by decide +kernel
private theorem hTR_o3 : triRankFastB 132 179 57 57 28 = 5082744 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 179 57 57 28 236 3 29 cML_o3 rIL_o3 870 40 253 0 0 = (942851, 6613801) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 179 57 57 28 236 3 29 cML_o3 rIL_o3 870 40 213 942851 6613801 = (5219370, 65325356) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 179 57 57 28 236 3 29 cML_o3 rIL_o3 870 40 173 5219370 65325356 = (9016283, 221560364) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 179 57 57 28 236 3 29 cML_o3 rIL_o3 870 40 133 9016283 221560364 = (11432923, 414661184) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 179 57 57 28 236 3 29 cML_o3 rIL_o3 870 40 93 11432923 414661184 = (12470984, 536403458) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 179 57 57 28 236 3 29 cML_o3 rIL_o3 870 40 53 12470984 536403458 = (12573247, 551664062) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 179 57 57 28 236 3 29 cML_o3 rIL_o3 870 40 13 12573247 551664062 = (12573247, 551664062) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 179 57 57 28 236 3 29 cML_o3 rIL_o3 870 13 0 12573247 551664062 = (12573247, 551664062) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 179 57 57 28 236 3 = (12573247, 551664062) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 57 + 236 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win4.lo win4.hi 1 (win4.ones 3) = true := by
  change rowCheck 1321 1430 1 ⟨132, 179, 57, 57, 28, 3, 888⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win4.o4: S=138, D=187, w=65, t=65, u=30, g=4, A=1862
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092]
private theorem hMF_o4 : cFastB 65 65 30 252 65 65 = 1116 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem hML_o4 : buildCMid 65 65 30 252 (nmin (187 + 1) 65) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1116 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 187 65 65 30 = (173538, 18940938, 7262060) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 138 65 65 30 80 108 0 = 1014252 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 138 65 65 30 80 28 1014252 = 6416176 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 138 65 65 30 28 0 6416176 = 6894241 := by decide +kernel
private theorem hTR_o4 : triRankFastB 138 187 65 65 30 = 6894241 := by
  apply triRankFastB_of_chunk
  rw [show 187 + 1 = 80 + 108 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 108 = 80 + 28 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 187 65 65 30 252 4 33 cML_o4 rIL_o4 1116 40 277 0 0 = (984501, 7888725) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 187 65 65 30 252 4 33 cML_o4 rIL_o4 1116 40 237 984501 7888725 = (6111391, 75715744) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 187 65 65 30 252 4 33 cML_o4 rIL_o4 1116 40 197 6111391 75715744 = (11418698, 265172613) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 187 65 65 30 252 4 33 cML_o4 rIL_o4 1116 40 157 11418698 265172613 = (14996898, 528050733) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 187 65 65 30 252 4 33 cML_o4 rIL_o4 1116 40 117 14996898 528050733 = (16793717, 728666615) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 187 65 65 30 252 4 33 cML_o4 rIL_o4 1116 40 77 16793717 728666615 = (17139997, 779150555) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 187 65 65 30 252 4 33 cML_o4 rIL_o4 1116 40 37 17139997 779150555 = (17140021, 779154982) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 187 65 65 30 252 4 33 cML_o4 rIL_o4 1116 37 0 17140021 779154982 = (17140021, 779154982) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 187 65 65 30 252 4 = (17140021, 779154982) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 65 + 252 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win4.lo win4.hi 1 (win4.ones 4) = true := by
  change rowCheck 1321 1430 1 ⟨138, 187, 65, 65, 30, 4, 1862⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win4.o5: S=174, D=240, w=80, t=78, u=37, g=5, A=464
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1006, 1042, 1077, 1111, 1144, 1176, 1207, 1237, 1266, 1294, 1321, 1347, 1372, 1396, 1419, 1441, 1462, 1482, 1501, 1519, 1536, 1552, 1567, 1581, 1594, 1606, 1617, 1627, 1636, 1644, 1651, 1657, 1662, 1666]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636]
private theorem hMF_o5 : cFastB 80 78 37 320 78 80 = 1669 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1669 = 40 := by decide +kernel
private theorem hML_o5 : buildCMid 80 78 37 320 (nmin (240 + 1) 78) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1669 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 240 80 78 37 = (335587, 46737308, 17313967) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 174 80 78 37 80 161 0 = 1020861 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 174 80 78 37 80 81 1020861 = 8459457 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 174 80 78 37 80 1 8459457 = 16509073 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 174 80 78 37 1 0 16509073 = 16509247 := by decide +kernel
private theorem hTR_o5 : triRankFastB 174 240 80 78 37 = 16509247 := by
  apply triRankFastB_of_chunk
  rw [show 240 + 1 = 80 + 161 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 161 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 240 80 78 37 320 5 40 cML_o5 rIL_o5 1669 40 360 0 0 = (1293901, 11649454) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 240 80 78 37 320 5 40 cML_o5 rIL_o5 1669 40 320 1293901 11649454 = (8978304, 111629034) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 240 80 78 37 320 5 40 cML_o5 rIL_o5 1669 40 280 8978304 111629034 = (20623094, 420024438) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 240 80 78 37 320 5 40 cML_o5 rIL_o5 1669 40 240 20623094 420024438 = (29986501, 979425002) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 240 80 78 37 320 5 40 cML_o5 rIL_o5 1669 40 200 29986501 979425002 = (36692401, 1643528442) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 240 80 78 37 320 5 40 cML_o5 rIL_o5 1669 40 160 36692401 1643528442 = (40727940, 2200354961) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 240 80 78 37 320 5 40 cML_o5 rIL_o5 1669 40 120 40727940 2200354961 = (42248020, 2466436492) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 240 80 78 37 320 5 40 cML_o5 rIL_o5 1669 40 80 42248020 2466436492 = (42370064, 2491901136) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 240 80 78 37 320 5 40 cML_o5 rIL_o5 1669 40 40 42370064 2491901136 = (42370064, 2491901136) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 240 80 78 37 320 5 40 cML_o5 rIL_o5 1669 40 0 42370064 2491901136 = (42370064, 2491901136) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 240 80 78 37 320 5 = (42370064, 2491901136) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 80 + 320 = 40 + 360 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 360 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win4.lo win4.hi 1 (win4.ones 5) = true := by
  change rowCheck 1321 1430 1 ⟨174, 240, 80, 78, 37, 5, 464⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win4.o6: S=193, D=265, w=87, t=87, u=42, g=6, A=362
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1117, 1158, 1198, 1237, 1275, 1312, 1348, 1383, 1417, 1450, 1482, 1513, 1543, 1572, 1600, 1627, 1653, 1678, 1702, 1725, 1747, 1768, 1788, 1807, 1825, 1842, 1858, 1873, 1887, 1900, 1912, 1923, 1933, 1942, 1950, 1957, 1963, 1968, 1972, 1975, 1977]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962]
private theorem hMF_o6 : cFastB 87 87 42 352 87 87 = 1978 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1978 = 44 := by decide +kernel
private theorem hML_o6 : buildCMid 87 87 42 352 (nmin (265 + 1) 87) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1978 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 265 87 87 42 = (440105, 67559579, 24786748) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 193 87 87 42 80 186 0 = 1099795 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 193 87 87 42 80 106 1099795 = 9201726 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 193 87 87 42 80 26 9201726 = 23637969 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 193 87 87 42 26 0 23637969 = 24208812 := by decide +kernel
private theorem hTR_o6 : triRankFastB 193 265 87 87 42 = 24208812 := by
  apply triRankFastB_of_chunk
  rw [show 265 + 1 = 80 + 186 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 186 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 265 87 87 42 352 6 44 cML_o6 rIL_o6 1978 40 399 0 0 = (1436701, 14367491) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 265 87 87 42 352 6 44 cML_o6 rIL_o6 1978 40 359 1436701 14367491 = (10063491, 135006531) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 265 87 87 42 352 6 44 cML_o6 rIL_o6 1978 40 319 10063491 135006531 = (25540655, 510224512) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 265 87 87 42 352 6 44 cML_o6 rIL_o6 1978 40 279 25540655 510224512 = (38765056, 1231681451) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 265 87 87 42 352 6 44 cML_o6 rIL_o6 1978 40 239 38765056 1231681451 = (48877896, 2176398791) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 265 87 87 42 352 6 44 cML_o6 rIL_o6 1978 40 199 48877896 2176398791 = (55825936, 3099383331) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 265 87 87 42 352 6 44 cML_o6 rIL_o6 1978 40 159 55825936 3099383331 = (59619511, 3749451895) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 265 87 87 42 352 6 44 cML_o6 rIL_o6 1978 40 119 59619511 3749451895 = (60725691, 3979397685) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 265 87 87 42 352 6 44 cML_o6 rIL_o6 1978 40 79 60725691 3979397685 = (60757123, 3987032851) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 265 87 87 42 352 6 44 cML_o6 rIL_o6 1978 40 39 60757123 3987032851 = (60757123, 3987032851) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 265 87 87 42 352 6 44 cML_o6 rIL_o6 1978 39 0 60757123 3987032851 = (60757123, 3987032851) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 265 87 87 42 352 6 = (60757123, 3987032851) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 87 + 352 = 40 + 399 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 399 = 40 + 359 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 359 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win4.lo win4.hi 1 (win4.ones 6) = true := by
  change rowCheck 1321 1430 1 ⟨193, 265, 87, 87, 42, 6, 362⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win4.o7: S=212, D=285, w=95, t=93, u=46, g=7, A=347
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1175, 1222, 1269, 1315, 1360, 1404, 1447, 1489, 1530, 1570, 1609, 1647, 1684, 1720, 1755, 1789, 1822, 1854, 1885, 1915, 1944, 1972, 1999, 2025, 2050, 2074, 2097, 2119, 2140, 2160, 2179, 2197, 2214, 2230, 2245, 2259, 2272, 2284, 2295, 2305, 2314, 2322, 2329, 2335, 2340, 2344]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317]
private theorem hMF_o7 : cFastB 95 93 46 380 93 95 = 2347 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2347 = 48 := by decide +kernel
private theorem hML_o7 : buildCMid 95 93 46 380 (nmin (285 + 1) 93) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2347 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 285 95 93 46 = (559900, 92609017, 34412171) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 212 95 93 46 80 206 0 = 1455216 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 212 95 93 46 80 126 1455216 = 11071115 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 212 95 93 46 80 46 11071115 = 31637165 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 212 95 93 46 46 0 31637165 = 34720177 := by decide +kernel
private theorem hTR_o7 : triRankFastB 212 285 95 93 46 = 34720177 := by
  apply triRankFastB_of_chunk
  rw [show 285 + 1 = 80 + 206 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 206 = 80 + 126 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 126 = 80 + 46 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 285 95 93 46 380 7 48 cML_o7 rIL_o7 2347 40 435 0 0 = (1549751, 17044683) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 285 95 93 46 380 7 48 cML_o7 rIL_o7 2347 40 395 1549751 17044683 = (10920391, 157322913) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 285 95 93 46 380 7 48 cML_o7 rIL_o7 2347 40 355 10920391 157322913 = (30141029, 593891898) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 285 95 93 46 380 7 48 cML_o7 rIL_o7 2347 40 315 30141029 593891898 = (47876476, 1464556837) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 285 95 93 46 380 7 48 cML_o7 rIL_o7 2347 40 275 47876476 1464556837 = (62019128, 2692414435) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 285 95 93 46 380 7 48 cML_o7 rIL_o7 2347 40 235 62019128 2692414435 = (72407108, 4005611335) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 285 95 93 46 380 7 48 cML_o7 rIL_o7 2347 40 195 72407108 4005611335 = (79039889, 5103798823) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 285 95 93 46 380 7 48 cML_o7 rIL_o7 2347 40 155 79039889 5103798823 = (82053044, 5716809300) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 285 95 93 46 380 7 48 cML_o7 rIL_o7 2347 40 115 82053044 5716809300 = (82582634, 5843408889) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 285 95 93 46 380 7 48 cML_o7 rIL_o7 2347 40 75 82582634 5843408889 = (82582664, 5843417354) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 285 95 93 46 380 7 48 cML_o7 rIL_o7 2347 40 35 82582664 5843417354 = (82582664, 5843417354) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 285 95 93 46 380 7 48 cML_o7 rIL_o7 2347 35 0 82582664 5843417354 = (82582664, 5843417354) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 285 95 93 46 380 7 = (82582664, 5843417354) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 95 + 380 = 40 + 435 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 435 = 40 + 395 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 395 = 40 + 355 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 355 = 40 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 315 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win4.lo win4.hi 1 (win4.ones 7) = true := by
  change rowCheck 1321 1430 1 ⟨212, 285, 95, 93, 46, 7, 347⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win4.o8: S=145, D=197, w=63, t=63, u=29, g=8, A=16987
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048]
private theorem hMF_o8 : cFastB 63 63 29 260 63 63 = 1050 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_o8 : buildCMid 63 63 29 260 (nmin (197 + 1) 63) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1050 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 197 63 63 29 = (174825, 19880875, 7107770) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 145 63 63 29 80 118 0 = 830691 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 145 63 63 29 80 38 830691 = 6232575 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 145 63 63 29 38 0 6232575 = 7376750 := by decide +kernel
private theorem hTR_o8 : triRankFastB 145 197 63 63 29 = 7376750 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 197 63 63 29 260 8 32 cML_o8 rIL_o8 1050 40 283 0 0 = (1020201, 12254163) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 197 63 63 29 260 8 32 cML_o8 rIL_o8 1050 40 243 1020201 12254163 = (6188793, 105780682) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 197 63 63 29 260 8 32 cML_o8 rIL_o8 1050 40 203 6188793 105780682 = (11240845, 334313972) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 197 63 63 29 260 8 32 cML_o8 rIL_o8 1050 40 163 11240845 334313972 = (14625565, 619638432) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 197 63 63 29 260 8 32 cML_o8 rIL_o8 1050 40 123 14625565 619638432 = (16331199, 828951934) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 197 63 63 29 260 8 32 cML_o8 rIL_o8 1050 40 83 16331199 828951934 = (16642079, 877737115) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 197 63 63 29 260 8 32 cML_o8 rIL_o8 1050 40 43 16642079 877737115 = (16642079, 877737115) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 197 63 63 29 260 8 32 cML_o8 rIL_o8 1050 40 3 16642079 877737115 = (16642079, 877737115) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 197 63 63 29 260 8 32 cML_o8 rIL_o8 1050 3 0 16642079 877737115 = (16642079, 877737115) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 197 63 63 29 260 8 = (16642079, 877737115) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 63 + 260 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win4.lo win4.hi 1 (win4.ones 8) = true := by
  change rowCheck 1321 1430 1 ⟨145, 197, 63, 63, 29, 8, 16987⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win4.o9: S=120, D=163, w=52, t=52, u=24, g=1, A=778
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o9 : cFastB 52 52 24 215 52 52 = 725 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_o9 : buildCMid 52 52 24 215 (nmin (163 + 1) 52) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 725 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 163 52 52 24 = (100050, 9410500, 3354650) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 120 52 52 24 80 84 0 = 701216 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 120 52 52 24 80 4 701216 = 3498636 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 120 52 52 24 4 0 3498636 = 3500991 := by decide +kernel
private theorem hTR_o9 : triRankFastB 120 163 52 52 24 = 3500991 := by
  apply triRankFastB_of_chunk
  rw [show 163 + 1 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 163 52 52 24 215 1 26 cML_o9 rIL_o9 725 40 227 0 0 = (859551, 4313853) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 163 52 52 24 215 1 26 cML_o9 rIL_o9 725 40 187 859551 4313853 = (4275144, 47332208) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 163 52 52 24 215 1 26 cML_o9 rIL_o9 725 40 147 4275144 47332208 = (7028533, 161712989) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 163 52 52 24 215 1 26 cML_o9 rIL_o9 725 40 107 7028533 161712989 = (8627033, 289811489) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 163 52 52 24 215 1 26 cML_o9 rIL_o9 725 40 67 8627033 289811489 = (9122039, 347104350) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 163 52 52 24 215 1 26 cML_o9 rIL_o9 725 40 27 9122039 347104350 = (9131208, 348455880) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 163 52 52 24 215 1 26 cML_o9 rIL_o9 725 27 0 9131208 348455880 = (9131208, 348455880) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 163 52 52 24 215 1 = (9131208, 348455880) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 52 + 215 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  exact hPK_o9_6
private theorem row_o9_ok : rowCheck win4.lo win4.hi 1 (win4.ones 9) = true := by
  change rowCheck 1321 1430 1 ⟨120, 163, 52, 52, 24, 1, 778⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win4.h0: S=62, D=84, w=26, t=26, u=12, g=1, A=85
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192, 194]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193]
private theorem hMF_h0 : cFastB 26 26 12 110 26 26 = 195 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 195 = 13 := by decide +kernel
private theorem hML_h0 : buildCMid 26 26 12 110 (nmin (84 + 1) 26) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 195 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 84 26 26 12 = (14040, 677755, 234182) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 62 26 26 12 80 5 0 = 255819 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 62 26 26 12 5 0 255819 = 257884 := by decide +kernel
private theorem hTR_h0 : triRankFastB 62 84 26 26 12 = 257884 := by
  apply triRankFastB_of_chunk
  rw [show 84 + 1 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 84 26 26 12 110 1 13 cML_h0 rIL_h0 195 40 96 0 0 = (297844, 1932407) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 84 26 26 12 110 1 13 cML_h0 rIL_h0 195 40 56 297844 1932407 = (602010, 10911337) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 84 26 26 12 110 1 13 cML_h0 rIL_h0 195 40 16 602010 10911337 = (641228, 13272526) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 84 26 26 12 110 1 13 cML_h0 rIL_h0 195 16 0 641228 13272526 = (641228, 13272526) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 84 26 26 12 110 1 = (641228, 13272526) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 26 + 110 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win4.lo win4.hi 2 (win4.h0) = true := by
  change rowCheck 1321 1430 2 ⟨62, 84, 26, 26, 12, 1, 85⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win4.h1: S=119, D=162, w=52, t=52, u=24, g=17, A=161
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697]
private theorem hMF_h1 : cFastB 52 52 24 214 52 52 = 725 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_h1 : buildCMid 52 52 24 214 (nmin (162 + 1) 52) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 17 725 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 162 52 52 24 = (99325, 9292325, 3329700) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 119 52 52 24 80 83 0 = 701216 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 119 52 52 24 80 3 701216 = 3431666 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 119 52 52 24 3 0 3431666 = 3432841 := by decide +kernel
private theorem hTR_h1 : triRankFastB 119 162 52 52 24 = 3432841 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 162 52 52 24 214 17 26 cML_h1 rIL_h1 725 40 226 0 0 = (758401, 15945256) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 162 52 52 24 214 17 26 cML_h1 rIL_h1 725 40 186 758401 15945256 = (3592586, 108250660) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 162 52 52 24 214 17 26 cML_h1 rIL_h1 725 40 146 3592586 108250660 = (5520246, 241164940) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 162 52 52 24 214 17 26 cML_h1 rIL_h1 725 40 106 5520246 241164940 = (6291070, 323352772) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 162 52 52 24 214 17 26 cML_h1 rIL_h1 725 40 66 6291070 323352772 = (6326643, 328311686) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 162 52 52 24 214 17 26 cML_h1 rIL_h1 725 40 26 6326643 328311686 = (6326643, 328311686) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 162 52 52 24 214 17 26 cML_h1 rIL_h1 725 26 0 6326643 328311686 = (6326643, 328311686) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 162 52 52 24 214 17 = (6326643, 328311686) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 52 + 214 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win4.lo win4.hi 2 (win4.h1) = true := by
  change rowCheck 1321 1430 2 ⟨119, 162, 52, 52, 24, 17, 161⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win4_ok : windowCheck win4 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
