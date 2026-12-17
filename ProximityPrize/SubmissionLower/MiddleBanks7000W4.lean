import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win4.o0: S=111, D=151, w=48, t=48, u=22, g=0, A=38341
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600]
private theorem hMF_o0 : cFastB 48 48 22 199 48 48 = 621 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_o0 : buildCMid 48 48 22 199 (nmin (151 + 1) 48) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 621 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 151 48 48 22 = (79488, 6922701, 2458010) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 111 48 48 22 80 72 0 = 645484 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 111 48 48 22 72 0 645484 = 2570950 := by decide +kernel
private theorem hTR_o0 : triRankFastB 111 151 48 48 22 = 2570950 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 207 0 0 = (794101, 3194273) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 167 794101 3194273 = (3572099, 37879709) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 127 3572099 37879709 = (5637963, 126850629) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 87 5637963 126850629 = (6712143, 214181529) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 47 6712143 214181529 = (6922323, 238245968) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 7 6922323 238245968 = (6922323, 238245968) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 7 0 6922323 238245968 = (6922323, 238245968) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 151 48 48 22 199 0 = (6922323, 238245968) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 48 + 199 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  exact hPK_o0_6
private theorem row_o0_ok : rowCheck win4.lo win4.hi 1 (win4.ones 0) = true := by
  change rowCheck 1481 1560 1 ⟨111, 151, 48, 48, 22, 0, 38341⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win4.o1: S=119, D=162, w=51, t=50, u=24, g=1, A=76493
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 424, 447, 469, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673]
private theorem hMF_o1 : cFastB 51 50 24 213 50 51 = 699 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 699 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 51 50 24 213 (nmin (162 + 1) 50) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 699 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 162 51 50 24 = (96138, 8970472, 3164088) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 119 51 50 24 80 83 0 = 668208 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 119 51 50 24 80 3 668208 = 3333708 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 119 51 50 24 3 0 3333708 = 3334883 := by decide +kernel
private theorem hTR_o1 : triRankFastB 119 162 51 50 24 = 3334883 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 162 51 50 24 213 1 26 cML_o1 rIL_o1 699 40 224 0 0 = (853601, 4284264) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 162 51 50 24 213 1 26 cML_o1 rIL_o1 699 40 184 853601 4284264 = (4152763, 46865965) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 162 51 50 24 213 1 26 cML_o1 rIL_o1 699 40 144 4152763 46865965 = (6762957, 158112372) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 162 51 50 24 213 1 26 cML_o1 rIL_o1 699 40 104 6762957 158112372 = (8258097, 279574032) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 162 51 50 24 213 1 26 cML_o1 rIL_o1 699 40 64 8258097 279574032 = (8697176, 330742426) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 162 51 50 24 213 1 26 cML_o1 rIL_o1 699 40 24 8697176 330742426 = (8702696, 331561770) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 162 51 50 24 213 1 26 cML_o1 rIL_o1 699 24 0 8702696 331561770 = (8702696, 331561770) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 162 51 50 24 213 1 = (8702696, 331561770) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 51 + 213 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win4.lo win4.hi 1 (win4.ones 1) = true := by
  change rowCheck 1481 1560 1 ⟨119, 162, 51, 50, 24, 1, 76493⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win4.o2: S=130, D=176, w=56, t=56, u=23, g=2, A=38246
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 563, 585, 606, 626, 645, 663, 680, 696, 711, 725, 738, 750, 761, 771, 780, 788, 795, 801, 806, 810, 813, 815]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803]
private theorem hMF_o2 : cFastB 56 56 23 232 56 56 = 816 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 816 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 56 56 23 232 (nmin (176 + 1) 56) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 816 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 176 56 56 23 = (121584, 12342748, 4342228) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 130 56 56 23 80 97 0 = 738475 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 130 56 56 23 80 17 738475 = 4516575 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 130 56 56 23 17 0 4516575 = 4630917 := by decide +kernel
private theorem hTR_o2 : triRankFastB 130 176 56 56 23 = 4630917 := by
  apply triRankFastB_of_chunk
  rw [show 176 + 1 = 80 + 97 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 97 = 80 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 176 56 56 23 232 2 28 cML_o2 rIL_o2 816 40 248 0 0 = (930951, 5599872) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 176 56 56 23 232 2 28 cML_o2 rIL_o2 816 40 208 930951 5599872 = (4965557, 58102281) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 176 56 56 23 232 2 28 cML_o2 rIL_o2 816 40 168 4965557 58102281 = (8468488, 199767455) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 176 56 56 23 232 2 28 cML_o2 rIL_o2 816 40 128 8468488 199767455 = (10677688, 374600175) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 176 56 56 23 232 2 28 cML_o2 rIL_o2 816 40 88 10677688 374600175 = (11597199, 481619961) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 176 56 56 23 232 2 28 cML_o2 rIL_o2 816 40 48 11597199 481619961 = (11675576, 493237927) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 176 56 56 23 232 2 28 cML_o2 rIL_o2 816 40 8 11675576 493237927 = (11675576, 493237927) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 176 56 56 23 232 2 28 cML_o2 rIL_o2 816 8 0 11675576 493237927 = (11675576, 493237927) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 176 56 56 23 232 2 = (11675576, 493237927) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 56 + 232 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win4.lo win4.hi 1 (win4.ones 2) = true := by
  change rowCheck 1481 1560 1 ⟨130, 176, 56, 56, 23, 2, 38246⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win4.o3: S=131, D=178, w=57, t=57, u=26, g=3, A=22788
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852]
private theorem hMF_o3 : cFastB 57 57 26 235 57 57 = 864 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_o3 : buildCMid 57 57 26 235 (nmin (178 + 1) 57) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 864 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 178 57 57 26 = (130032, 13362768, 4777218) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 131 57 57 26 80 99 0 = 761925 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 131 57 57 26 80 19 761925 = 4802260 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 131 57 57 26 19 0 4802260 = 4958535 := by decide +kernel
private theorem hTR_o3 : triRankFastB 131 178 57 57 26 = 4958535 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 178 57 57 26 235 3 29 cML_o3 rIL_o3 864 40 252 0 0 = (936901, 6572312) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 178 57 57 26 235 3 29 cML_o3 rIL_o3 864 40 212 936901 6572312 = (5160932, 64831567) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 178 57 57 26 235 3 29 cML_o3 rIL_o3 864 40 172 5160932 64831567 = (8892559, 218862294) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 178 57 57 26 235 3 29 cML_o3 rIL_o3 864 40 132 8892559 218862294 = (11253399, 407773134) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 178 57 57 26 235 3 29 cML_o3 rIL_o3 864 40 92 11253399 407773134 = (12247398, 524378974) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 178 57 57 26 235 3 29 cML_o3 rIL_o3 864 40 52 12247398 524378974 = (12337474, 537818918) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 178 57 57 26 235 3 29 cML_o3 rIL_o3 864 40 12 12337474 537818918 = (12337474, 537818918) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 178 57 57 26 235 3 29 cML_o3 rIL_o3 864 12 0 12337474 537818918 = (12337474, 537818918) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 178 57 57 26 235 3 = (12337474, 537818918) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 57 + 235 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win4.lo win4.hi 1 (win4.ones 3) = true := by
  change rowCheck 1481 1560 1 ⟨131, 178, 57, 57, 26, 3, 22788⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win4.o4: S=147, D=200, w=64, t=64, u=29, g=4, A=1279
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 674, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059]
private theorem hMF_o4 : cFastB 64 64 29 264 64 64 = 1080 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem hML_o4 : buildCMid 64 64 29 264 (nmin (200 + 1) 64) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1080 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 200 64 64 29 = (182520, 21073590, 7530065) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 147 64 64 29 80 121 0 = 834480 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 147 64 64 29 80 41 834480 = 6382520 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 147 64 64 29 41 0 6382520 = 7791320 := by decide +kernel
private theorem hTR_o4 : triRankFastB 147 200 64 64 29 = 7791320 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 200 64 64 29 264 4 32 cML_o4 rIL_o4 1080 40 288 0 0 = (1061851, 8505432) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 200 64 64 29 264 4 32 cML_o4 rIL_o4 1080 40 248 1061851 8505432 = (6561949, 82268146) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 200 64 64 29 264 4 32 cML_o4 rIL_o4 1080 40 208 6561949 82268146 = (12237774, 290915324) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 200 64 64 29 264 4 32 cML_o4 rIL_o4 1080 40 168 12237774 290915324 = (16231894, 590201844) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 200 64 64 29 264 4 32 cML_o4 rIL_o4 1080 40 128 16231894 590201844 = (18498030, 847868156) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 200 64 64 29 264 4 32 cML_o4 rIL_o4 1080 40 88 18498030 847868156 = (19169120, 948223885) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 200 64 64 29 264 4 32 cML_o4 rIL_o4 1080 40 48 19169120 948223885 = (19182462, 950660287) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 200 64 64 29 264 4 32 cML_o4 rIL_o4 1080 40 8 19182462 950660287 = (19182462, 950660287) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 200 64 64 29 264 4 32 cML_o4 rIL_o4 1080 8 0 19182462 950660287 = (19182462, 950660287) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 200 64 64 29 264 4 = (19182462, 950660287) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 64 + 264 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win4.lo win4.hi 1 (win4.ones 4) = true := by
  change rowCheck 1481 1560 1 ⟨147, 200, 64, 64, 29, 4, 1279⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win4.o5: S=153, D=208, w=66, t=66, u=31, g=5, A=1412
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 687, 717, 746, 774, 801, 827, 852, 876, 899, 921, 942, 962, 981, 999, 1016, 1032, 1047, 1061, 1074, 1086, 1097, 1107, 1116, 1124, 1131, 1137, 1142, 1146, 1149, 1151]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145]
private theorem hMF_o5 : cFastB 66 66 31 274 66 66 = 1152 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1152 = 33 := by decide +kernel
private theorem hML_o5 : buildCMid 66 66 31 274 (nmin (208 + 1) 66) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1152 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 208 66 66 31 = (202752, 24320352, 8650688) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 153 66 66 31 80 129 0 = 850066 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 153 66 66 31 80 49 850066 = 6746871 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 153 66 66 31 49 0 6746871 = 9028635 := by decide +kernel
private theorem hTR_o5 : triRankFastB 153 208 66 66 31 = 9028635 := by
  apply triRankFastB_of_chunk
  rw [show 208 + 1 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 208 66 66 31 274 5 33 cML_o5 rIL_o5 1152 40 300 0 0 = (1103501, 9941006) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 208 66 66 31 274 5 33 cML_o5 rIL_o5 1152 40 260 1103501 9941006 = (7014783, 93450929) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 208 66 66 31 274 5 33 cML_o5 rIL_o5 1152 40 220 7014783 93450929 = (13391857, 328360585) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 208 66 66 31 274 5 33 cML_o5 rIL_o5 1152 40 180 13391857 328360585 = (17980577, 672254505) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 208 66 66 31 274 5 33 cML_o5 rIL_o5 1152 40 140 17980577 672254505 = (20726097, 985114825) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 208 66 66 31 274 5 33 cML_o5 rIL_o5 1152 40 100 20726097 985114825 = (21704632, 1132520796) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 208 66 66 31 274 5 33 cML_o5 rIL_o5 1152 40 60 21704632 1132520796 = (21755309, 1141804673) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 208 66 66 31 274 5 33 cML_o5 rIL_o5 1152 40 20 21755309 1141804673 = (21755309, 1141804673) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 208 66 66 31 274 5 33 cML_o5 rIL_o5 1152 20 0 21755309 1141804673 = (21755309, 1141804673) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 208 66 66 31 274 5 = (21755309, 1141804673) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 66 + 274 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win4.lo win4.hi 1 (win4.ones 5) = true := by
  change rowCheck 1481 1560 1 ⟨153, 208, 66, 66, 31, 5, 1412⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win4.o6: S=158, D=215, w=69, t=69, u=31, g=6, A=1532
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 752, 783, 813, 842, 870, 897, 923, 948, 972, 995, 1017, 1038, 1058, 1077, 1095, 1112, 1128, 1143, 1157, 1170, 1182, 1193, 1203, 1212, 1220, 1227, 1233, 1238, 1242, 1245, 1247]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233]
private theorem hMF_o6 : cFastB 69 69 31 284 69 69 = 1248 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1248 = 35 := by decide +kernel
private theorem hML_o6 : buildCMid 69 69 31 284 (nmin (215 + 1) 69) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1248 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 215 69 69 31 = (226512, 28125136, 10070864) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 158 69 69 31 80 136 0 = 893851 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 158 69 69 31 80 56 893851 = 7164686 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 158 69 69 31 56 0 7164686 = 10380691 := by decide +kernel
private theorem hTR_o6 : triRankFastB 158 215 69 69 31 = 10380691 := by
  apply triRankFastB_of_chunk
  rw [show 215 + 1 = 80 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 136 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 215 69 69 31 284 6 35 cML_o6 rIL_o6 1248 40 313 0 0 = (1139201, 11400541) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 215 69 69 31 284 6 35 cML_o6 rIL_o6 1248 40 273 1139201 11400541 = (7450310, 104708389) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 215 69 69 31 284 6 35 cML_o6 rIL_o6 1248 40 233 7450310 104708389 = (14670960, 366156750) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 215 69 69 31 284 6 35 cML_o6 rIL_o6 1248 40 193 14670960 366156750 = (19971239, 758270962) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 215 69 69 31 284 6 35 cML_o6 rIL_o6 1248 40 153 19971239 758270962 = (23274719, 1132116282) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 215 69 69 31 284 6 35 cML_o6 rIL_o6 1248 40 113 23274719 1132116282 = (24624169, 1335263342) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 215 69 69 31 284 6 35 cML_o6 rIL_o6 1248 40 73 24624169 1335263342 = (24749063, 1358187679) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 215 69 69 31 284 6 35 cML_o6 rIL_o6 1248 40 33 24749063 1358187679 = (24749063, 1358187679) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 215 69 69 31 284 6 35 cML_o6 rIL_o6 1248 33 0 24749063 1358187679 = (24749063, 1358187679) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 215 69 69 31 284 6 = (24749063, 1358187679) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 69 + 284 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win4.lo win4.hi 1 (win4.ones 6) = true := by
  change rowCheck 1481 1560 1 ⟨158, 215, 69, 69, 31, 6, 1532⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win4.o7: S=160, D=216, w=72, t=72, u=32, g=7, A=3356
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 857, 888, 918, 947, 975, 1002, 1028, 1053, 1077, 1100, 1122, 1143, 1163, 1182, 1200, 1217, 1233, 1248, 1262, 1275, 1287, 1298, 1308, 1317, 1325, 1332, 1338, 1343, 1347, 1350, 1352]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322]
private theorem hMF_o7 : cFastB 72 72 32 288 72 72 = 1353 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1353 = 36 := by decide +kernel
private theorem hML_o7 : buildCMid 72 72 32 288 (nmin (216 + 1) 72) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1353 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 216 72 72 32 = (244893, 30700472, 11339240) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 160 72 72 32 80 137 0 = 1053805 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 160 72 72 32 80 57 1053805 = 7948525 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 160 72 72 32 57 0 7948525 = 11411313 := by decide +kernel
private theorem hTR_o7 : triRankFastB 160 216 72 72 32 = 11411313 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 216 72 72 32 288 7 36 cML_o7 rIL_o7 1353 40 320 0 0 = (1139201, 12539742) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 216 72 72 32 288 7 36 cML_o7 rIL_o7 1353 40 280 1139201 12539742 = (7607314, 112638735) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 216 72 72 32 288 7 36 cML_o7 rIL_o7 1353 40 240 7607314 112638735 = (15453997, 390871754) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 216 72 72 32 288 7 36 cML_o7 rIL_o7 1353 40 200 15453997 390871754 = (21240062, 812021741) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 216 72 72 32 288 7 36 cML_o7 rIL_o7 1353 40 160 21240062 812021741 = (24861362, 1217635701) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 216 72 72 32 288 7 36 cML_o7 rIL_o7 1353 40 120 24861362 1217635701 = (26362932, 1442172675) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 216 72 72 32 288 7 36 cML_o7 rIL_o7 1353 40 80 26362932 1442172675 = (26513897, 1469787997) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 216 72 72 32 288 7 36 cML_o7 rIL_o7 1353 40 40 26513897 1469787997 = (26513897, 1469787997) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 216 72 72 32 288 7 36 cML_o7 rIL_o7 1353 40 0 26513897 1469787997 = (26513897, 1469787997) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 216 72 72 32 288 7 = (26513897, 1469787997) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 72 + 288 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win4.lo win4.hi 1 (win4.ones 7) = true := by
  change rowCheck 1481 1560 1 ⟨160, 216, 72, 72, 32, 7, 3356⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win4.o8: S=166, D=224, w=75, t=75, u=32, g=8, A=5817
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 891, 924, 956, 987, 1017, 1046, 1074, 1101, 1127, 1152, 1176, 1199, 1221, 1242, 1262, 1281, 1299, 1316, 1332, 1347, 1361, 1374, 1386, 1397, 1407, 1416, 1424, 1431, 1437, 1442, 1446, 1449, 1451]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413]
private theorem hMF_o8 : cFastB 75 75 32 299 75 75 = 1452 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1452 = 38 := by decide +kernel
private theorem hML_o8 : buildCMid 75 75 32 299 (nmin (224 + 1) 75) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1452 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 224 75 75 32 = (272250, 35413796, 13077592) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 166 75 75 32 80 145 0 = 1101083 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 166 75 75 32 80 65 1101083 = 8352057 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 166 75 75 32 65 0 8352057 = 13158606 := by decide +kernel
private theorem hTR_o8 : triRankFastB 166 224 75 75 32 = 13158606 := by
  apply triRankFastB_of_chunk
  rw [show 224 + 1 = 80 + 145 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 145 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 224 75 75 32 299 8 38 cML_o8 rIL_o8 1452 40 334 0 0 = (1180851, 14177616) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 224 75 75 32 299 8 38 cML_o8 rIL_o8 1452 40 294 1180851 14177616 = (8012440, 125357471) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 224 75 75 32 299 8 38 cML_o8 rIL_o8 1452 40 254 8012440 125357471 = (16850520, 433836666) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 224 75 75 32 299 8 38 cML_o8 rIL_o8 1452 40 214 16850520 433836666 = (23502230, 911505500) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 224 75 75 32 299 8 38 cML_o8 rIL_o8 1452 40 174 23502230 911505500 = (27830950, 1392779060) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 224 75 75 32 299 8 38 cML_o8 rIL_o8 1452 40 134 27830950 1392779060 = (29854826, 1694932028) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 224 75 75 32 299 8 38 cML_o8 rIL_o8 1452 40 94 29854826 1694932028 = (30172316, 1753280118) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 224 75 75 32 299 8 38 cML_o8 rIL_o8 1452 40 54 30172316 1753280118 = (30172316, 1753280118) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 224 75 75 32 299 8 38 cML_o8 rIL_o8 1452 40 14 30172316 1753280118 = (30172316, 1753280118) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 224 75 75 32 299 8 38 cML_o8 rIL_o8 1452 14 0 30172316 1753280118 = (30172316, 1753280118) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 224 75 75 32 299 8 = (30172316, 1753280118) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 75 + 299 = 40 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 334 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win4.lo win4.hi 1 (win4.ones 8) = true := by
  change rowCheck 1481 1560 1 ⟨166, 224, 75, 75, 32, 8, 5817⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win4.o9: S=136, D=184, w=59, t=59, u=25, g=1, A=746
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 610, 634, 657, 679, 700, 720, 739, 757, 774, 790, 805, 819, 832, 844, 855, 865, 874, 882, 889, 895, 900, 904, 907, 909]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897]
private theorem hMF_o9 : cFastB 59 59 25 243 59 59 = 910 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 910 = 30 := by decide +kernel
private theorem hML_o9 : buildCMid 59 59 25 243 (nmin (184 + 1) 59) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 910 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 184 59 59 25 = (141505, 15033655, 5344365) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 136 59 59 25 80 105 0 = 792961 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 136 59 59 25 80 25 792961 = 5288075 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 136 59 59 25 25 0 5288075 = 5633225 := by decide +kernel
private theorem hTR_o9 : triRankFastB 136 184 59 59 25 = 5633225 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 184 59 59 25 243 1 30 cML_o9 rIL_o9 910 40 262 0 0 = (984501, 4935222) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 184 59 59 25 243 1 30 cML_o9 rIL_o9 910 40 222 984501 4935222 = (5601767, 55673496) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 184 59 59 25 243 1 30 cML_o9 rIL_o9 910 40 182 5601767 55673496 = (9950106, 208016628) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 184 59 59 25 243 1 30 cML_o9 rIL_o9 910 40 142 9950106 208016628 = (12877466, 422204328) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 184 59 59 25 243 1 30 cML_o9 rIL_o9 910 40 102 12877466 422204328 = (14351666, 586315436) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 184 59 59 25 243 1 30 cML_o9 rIL_o9 910 40 62 14351666 586315436 = (14628926, 626513249) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 184 59 59 25 243 1 30 cML_o9 rIL_o9 910 40 22 14628926 626513249 = (14628926, 626513249) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 184 59 59 25 243 1 30 cML_o9 rIL_o9 910 22 0 14628926 626513249 = (14628926, 626513249) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 184 59 59 25 243 1 = (14628926, 626513249) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 59 + 243 = 40 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 262 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win4.lo win4.hi 1 (win4.ones 9) = true := by
  change rowCheck 1481 1560 1 ⟨136, 184, 59, 59, 25, 1, 746⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win4.h0: S=61, D=83, w=26, t=26, u=12, g=1, A=83
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192, 194]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193]
private theorem hMF_h0 : cFastB 26 26 12 109 26 26 = 195 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 195 = 13 := by decide +kernel
private theorem hML_h0 : buildCMid 26 26 12 109 (nmin (83 + 1) 26) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 195 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 83 26 26 12 = (13845, 661375, 230841) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 61 26 26 12 80 4 0 = 247154 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 61 26 26 12 4 0 247154 = 248329 := by decide +kernel
private theorem hTR_h0 : triRankFastB 61 83 26 26 12 = 248329 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 83 26 26 12 109 1 13 cML_h0 rIL_h0 195 40 95 0 0 = (293385, 1902833) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 83 26 26 12 109 1 13 cML_h0 rIL_h0 195 40 55 293385 1902833 = (589751, 10624329) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 83 26 26 12 109 1 13 cML_h0 rIL_h0 195 40 15 589751 10624329 = (625356, 12757499) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 83 26 26 12 109 1 13 cML_h0 rIL_h0 195 15 0 625356 12757499 = (625356, 12757499) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 83 26 26 12 109 1 = (625356, 12757499) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 26 + 109 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win4.lo win4.hi 2 (win4.h0) = true := by
  change rowCheck 1481 1560 2 ⟨61, 83, 26, 26, 12, 1, 83⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win4.h1: S=136, D=184, w=60, t=60, u=28, g=16, A=152
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888, 924]
private theorem hMF_h1 : cFastB 60 60 28 244 60 60 = 957 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem hML_h1 : buildCMid 60 60 28 244 (nmin (184 + 1) 60) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 957 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 184 60 60 28 = (148335, 15794966, 5743682) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 136 60 60 28 80 105 0 = 844918 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 136 60 60 28 80 25 844918 = 5541057 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 136 60 60 28 25 0 5541057 = 5886207 := by decide +kernel
private theorem hTR_h1 : triRankFastB 136 184 60 60 28 = 5886207 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 184 60 60 28 244 16 30 cML_h1 rIL_h1 957 40 264 0 0 = (895251, 17920152) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 184 60 60 28 244 16 30 cML_h1 rIL_h1 957 40 224 895251 17920152 = (5091631, 134971026) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 184 60 60 28 244 16 30 cML_h1 rIL_h1 957 40 184 5091631 134971026 = (8672596, 351107018) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 184 60 60 28 244 16 30 cML_h1 rIL_h1 957 40 144 8672596 351107018 = (10722376, 555136138) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 184 60 60 28 244 16 30 cML_h1 rIL_h1 957 40 104 10722376 555136138 = (11304112, 634131374) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 184 60 60 28 244 16 30 cML_h1 rIL_h1 957 40 64 11304112 634131374 = (11308278, 634844766) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 184 60 60 28 244 16 30 cML_h1 rIL_h1 957 40 24 11308278 634844766 = (11308278, 634844766) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 184 60 60 28 244 16 30 cML_h1 rIL_h1 957 24 0 11308278 634844766 = (11308278, 634844766) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 184 60 60 28 244 16 = (11308278, 634844766) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 60 + 244 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win4.lo win4.hi 2 (win4.h1) = true := by
  change rowCheck 1481 1560 2 ⟨136, 184, 60, 60, 28, 16, 152⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win4_ok : windowCheck win4 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
