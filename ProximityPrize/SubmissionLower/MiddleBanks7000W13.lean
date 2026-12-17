import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win13.o0: S=111, D=151, w=48, t=48, u=22, g=0, A=69447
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
private theorem row_o0_ok : rowCheck win13.lo win13.hi 1 (win13.ones 0) = true := by
  change rowCheck 2551 2700 1 ⟨111, 151, 48, 48, 22, 0, 69447⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win13.o1: S=124, D=169, w=53, t=53, u=25, g=1, A=69313
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751, 753]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753]
private theorem hMF_o1 : cFastB 53 53 25 222 53 53 = 754 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 754 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 53 53 25 222 (nmin (169 + 1) 53) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 754 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 169 53 53 25 = (108199, 10528856, 3704831) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 124 53 53 25 80 90 0 = 683295 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 124 53 53 25 80 10 683295 = 3879495 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 124 53 53 25 10 0 3879495 = 3905290 := by decide +kernel
private theorem hTR_o1 : triRankFastB 124 169 53 53 25 = 3905290 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 169 53 53 25 222 1 27 cML_o1 rIL_o1 754 40 235 0 0 = (895251, 4491387) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 169 53 53 25 222 1 27 cML_o1 rIL_o1 754 40 195 895251 4491387 = (4576822, 49677461) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 169 53 53 25 222 1 27 cML_o1 rIL_o1 754 40 155 4576822 49677461 = (7640724, 173796243) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 169 53 53 25 222 1 27 cML_o1 rIL_o1 754 40 115 7640724 173796243 = (9505444, 321501463) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 169 53 53 25 222 1 27 cML_o1 rIL_o1 754 40 75 9505444 321501463 = (10193340, 401102083) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 169 53 53 25 222 1 27 cML_o1 rIL_o1 754 40 35 10193340 401102083 = (10226775, 406013822) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 169 53 53 25 222 1 27 cML_o1 rIL_o1 754 35 0 10226775 406013822 = (10226775, 406013822) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 169 53 53 25 222 1 = (10226775, 406013822) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 53 + 222 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win13.lo win13.hi 1 (win13.ones 1) = true := by
  change rowCheck 2551 2700 1 ⟨124, 169, 53, 53, 25, 1, 69313⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win13.o2: S=137, D=186, w=59, t=57, u=28, g=2, A=50636
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921]
private theorem hMF_o2 : cFastB 59 57 28 245 57 59 = 925 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 925 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 59 57 28 245 (nmin (186 + 1) 57) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 925 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 186 59 57 28 = (145774, 15629548, 5551793) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 137 59 57 28 80 107 0 = 774554 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 137 59 57 28 80 27 774554 = 5401633 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 137 59 57 28 27 0 5401633 = 5830978 := by decide +kernel
private theorem hTR_o2 : triRankFastB 137 186 59 57 28 = 5830978 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 186 59 57 28 245 2 30 cML_o2 rIL_o2 925 40 264 0 0 = (990451, 5955262) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 186 59 57 28 245 2 30 cML_o2 rIL_o2 925 40 224 990451 5955262 = (5690738, 62647987) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 186 59 57 28 245 2 30 cML_o2 rIL_o2 925 40 184 5690738 62647987 = (10109724, 226478241) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 186 59 57 28 245 2 30 cML_o2 rIL_o2 925 40 144 10109724 226478241 = (13073864, 450414181) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 186 59 57 28 245 2 30 cML_o2 rIL_o2 925 40 104 13073864 450414181 = (14560735, 619416564) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 186 59 57 28 245 2 30 cML_o2 rIL_o2 925 40 64 14560735 619416564 = (14835745, 659890505) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 186 59 57 28 245 2 30 cML_o2 rIL_o2 925 40 24 14835745 659890505 = (14835745, 659890505) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 186 59 57 28 245 2 30 cML_o2 rIL_o2 925 24 0 14835745 659890505 = (14835745, 659890505) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 186 59 57 28 245 2 = (14835745, 659890505) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 59 + 245 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win13.lo win13.hi 1 (win13.ones 2) = true := by
  change rowCheck 2551 2700 1 ⟨137, 186, 59, 57, 28, 2, 50636⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win13.o3: S=149, D=202, w=65, t=64, u=31, g=3, A=7512
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 655, 685, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104]
private theorem hMF_o3 : cFastB 65 64 31 267 64 65 = 1119 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1119 = 33 := by decide +kernel
private theorem hML_o3 : buildCMid 65 64 31 267 (nmin (202 + 1) 64) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1119 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 202 65 64 31 = (190822, 22266777, 8017142) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 149 65 64 31 80 123 0 = 877210 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 149 65 64 31 80 43 877210 = 6665626 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 149 65 64 31 43 0 6665626 = 8288584 := by decide +kernel
private theorem hTR_o3 : triRankFastB 149 202 65 64 31 = 8288584 := by
  apply triRankFastB_of_chunk
  rw [show 202 + 1 = 80 + 123 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 123 = 80 + 43 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 202 65 64 31 267 3 33 cML_o3 rIL_o3 1119 40 292 0 0 = (1079701, 7568048) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 202 65 64 31 267 3 33 cML_o3 rIL_o3 1119 40 252 1079701 7568048 = (6784129, 76580798) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 202 65 64 31 267 3 33 cML_o3 rIL_o3 1119 40 212 6784129 76580798 = (12872816, 281890549) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 202 65 64 31 267 3 33 cML_o3 rIL_o3 1119 40 172 12872816 281890549 = (17241276, 593509809) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 202 65 64 31 267 3 33 cML_o3 rIL_o3 1119 40 132 17241276 593509809 = (19819336, 877674669) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 202 65 64 31 267 3 33 cML_o3 rIL_o3 1119 40 92 19819336 877674669 = (20701355, 1006967522) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 202 65 64 31 267 3 33 cML_o3 rIL_o3 1119 40 52 20701355 1006967522 = (20739665, 1013824094) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 202 65 64 31 267 3 33 cML_o3 rIL_o3 1119 40 12 20739665 1013824094 = (20739665, 1013824094) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 202 65 64 31 267 3 33 cML_o3 rIL_o3 1119 12 0 20739665 1013824094 = (20739665, 1013824094) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 202 65 64 31 267 3 = (20739665, 1013824094) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 65 + 267 = 40 + 292 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 292 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win13.lo win13.hi 1 (win13.ones 3) = true := by
  change rowCheck 2551 2700 1 ⟨149, 202, 65, 64, 31, 3, 7512⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win13.o4: S=164, D=223, w=71, t=70, u=33, g=4, A=4032
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 798, 830, 861, 891, 920, 948, 975, 1001, 1026, 1050, 1073, 1095, 1116, 1136, 1155, 1173, 1190, 1206, 1221, 1235, 1248, 1260, 1271, 1281, 1290, 1298, 1305, 1311, 1316, 1320, 1323]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302]
private theorem hMF_o4 : cFastB 71 70 33 294 70 71 = 1325 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1325 = 36 := by decide +kernel
private theorem hML_o4 : buildCMid 71 70 33 294 (nmin (223 + 1) 70) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1325 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 223 71 70 33 = (249798, 32135882, 11457269) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 164 71 70 33 80 144 0 = 907732 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 164 71 70 33 80 64 907732 = 7417099 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 164 71 70 33 64 0 7417099 = 11909684 := by decide +kernel
private theorem hTR_o4 : triRankFastB 164 223 71 70 33 = 11909684 := by
  apply triRankFastB_of_chunk
  rw [show 223 + 1 = 80 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 144 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 223 71 70 33 294 4 36 cML_o4 rIL_o4 1325 40 325 0 0 = (1198701, 9596529) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 223 71 70 33 294 4 36 cML_o4 rIL_o4 1325 40 285 1198701 9596529 = (8016982, 94349070) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 223 71 70 33 294 4 36 cML_o4 rIL_o4 1325 40 245 8016982 94349070 = (16345832, 351619425) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 223 71 70 33 294 4 36 cML_o4 rIL_o4 1325 40 205 16345832 351619425 = (22706854, 779159318) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 223 71 70 33 294 4 36 cML_o4 rIL_o4 1325 40 165 22706854 779159318 = (26948434, 1231088858) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 223 71 70 33 294 4 36 cML_o4 rIL_o4 1325 40 125 26948434 1231088858 = (29079109, 1539387950) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 223 71 70 33 294 4 36 cML_o4 rIL_o4 1325 40 85 29079109 1539387950 = (29512689, 1617132339) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 223 71 70 33 294 4 36 cML_o4 rIL_o4 1325 40 45 29512689 1617132339 = (29512971, 1617193576) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 223 71 70 33 294 4 36 cML_o4 rIL_o4 1325 40 5 29512971 1617193576 = (29512971, 1617193576) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 223 71 70 33 294 4 36 cML_o4 rIL_o4 1325 5 0 29512971 1617193576 = (29512971, 1617193576) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 223 71 70 33 294 4 = (29512971, 1617193576) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 71 + 294 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 325 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win13.lo win13.hi 1 (win13.ones 4) = true := by
  change rowCheck 2551 2700 1 ⟨164, 223, 71, 70, 33, 4, 4032⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win13.o5: S=176, D=239, w=76, t=76, u=36, g=5, A=3818
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 887, 922, 956, 989, 1021, 1052, 1082, 1111, 1139, 1166, 1192, 1217, 1241, 1264, 1286, 1307, 1327, 1346, 1364, 1381, 1397, 1412, 1426, 1439, 1451, 1462, 1472, 1481, 1489, 1496, 1502, 1507, 1511, 1514, 1516]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515]
private theorem hMF_o5 : cFastB 76 76 36 315 76 76 = 1517 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1517 = 38 := by decide +kernel
private theorem hML_o5 : buildCMid 76 76 36 315 (nmin (239 + 1) 76) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1517 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 239 76 76 36 = (306434, 42248450, 15070914) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 176 76 76 36 80 160 0 = 971785 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 176 76 76 36 80 80 971785 = 8023003 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 176 76 76 36 80 0 8023003 = 15702057 := by decide +kernel
private theorem hTR_o5 : triRankFastB 176 239 76 76 36 = 15702057 := by
  apply triRankFastB_of_chunk
  rw [show 239 + 1 = 80 + 160 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 160 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 351 0 0 = (1287951, 11596065) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 311 1287951 11596065 = (8889117, 111047641) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 271 8889117 111047641 = (19371540, 414517748) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 231 19371540 414517748 = (27680406, 945923508) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 191 27680406 945923508 = (33565906, 1554486808) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 151 33565906 1554486808 = (37024287, 2046521073) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 111 37024287 2046521073 = (38223217, 2261127025) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 71 38223217 2261127025 = (38288777, 2275049497) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 31 38288777 2275049497 = (38288777, 2275049497) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 31 0 38288777 2275049497 = (38288777, 2275049497) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 239 76 76 36 315 5 = (38288777, 2275049497) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 76 + 315 = 40 + 351 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 351 = 40 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 311 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win13.lo win13.hi 1 (win13.ones 5) = true := by
  change rowCheck 2551 2700 1 ⟨176, 239, 76, 76, 36, 5, 3818⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win13.o6: S=186, D=253, w=80, t=80, u=38, g=6, A=4605
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 974, 1011, 1047, 1082, 1116, 1149, 1181, 1212, 1242, 1271, 1299, 1326, 1352, 1377, 1401, 1424, 1446, 1467, 1487, 1506, 1524, 1541, 1557, 1572, 1586, 1599, 1611, 1622, 1632, 1641, 1649, 1656, 1662, 1667, 1671, 1674, 1676]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659]
private theorem hMF_o6 : cFastB 80 80 38 333 80 80 = 1677 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1677 = 40 := by decide +kernel
private theorem hML_o6 : buildCMid 80 80 38 333 (nmin (253 + 1) 80) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1677 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 253 80 80 38 = (358878, 52340288, 18588804) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 186 80 80 38 80 174 0 = 989971 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 186 80 80 38 80 94 989971 = 8347147 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 186 80 80 38 80 14 8347147 = 19305467 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 186 80 80 38 14 0 19305467 = 19404167 := by decide +kernel
private theorem hTR_o6 : triRankFastB 186 253 80 80 38 = 19404167 := by
  apply triRankFastB_of_chunk
  rw [show 253 + 1 = 80 + 174 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 174 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 253 80 80 38 333 6 40 cML_o6 rIL_o6 1677 40 373 0 0 = (1365301, 13655423) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 253 80 80 38 333 6 40 cML_o6 rIL_o6 1677 40 333 1365301 13655423 = (9521647, 127808703) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 253 80 80 38 333 6 40 cML_o6 rIL_o6 1677 40 293 9521647 127808703 = (21994770, 475590437) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 253 80 80 38 333 6 40 cML_o6 rIL_o6 1677 40 253 21994770 475590437 = (32134399, 1102946080) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 253 80 80 38 333 6 40 cML_o6 rIL_o6 1677 40 213 32134399 1102946080 = (39600899, 1859358660) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 253 80 80 38 333 6 40 cML_o6 rIL_o6 1677 40 173 39600899 1859358660 = (44384199, 2531558440) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 253 80 80 38 333 6 40 cML_o6 rIL_o6 1677 40 133 44384199 2531558440 = (46537944, 2915563628) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 253 80 80 38 333 6 40 cML_o6 rIL_o6 1677 40 93 46537944 2915563628 = (46861590, 2984377988) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 253 80 80 38 333 6 40 cML_o6 rIL_o6 1677 40 53 46861590 2984377988 = (46861590, 2984377988) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 253 80 80 38 333 6 40 cML_o6 rIL_o6 1677 40 13 46861590 2984377988 = (46861590, 2984377988) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 253 80 80 38 333 6 40 cML_o6 rIL_o6 1677 13 0 46861590 2984377988 = (46861590, 2984377988) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 253 80 80 38 333 6 = (46861590, 2984377988) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 80 + 333 = 40 + 373 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 373 = 40 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 333 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win13.lo win13.hi 1 (win13.ones 6) = true := by
  change rowCheck 2551 2700 1 ⟨186, 253, 80, 80, 38, 6, 4605⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win13.o7: S=194, D=263, w=85, t=84, u=39, g=7, A=5855
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1100, 1139, 1177, 1214, 1250, 1285, 1319, 1352, 1384, 1415, 1445, 1474, 1502, 1529, 1555, 1580, 1604, 1627, 1649, 1670, 1690, 1709, 1727, 1744, 1760, 1775, 1789, 1802, 1814, 1825, 1835, 1844, 1852, 1859, 1865, 1870, 1874, 1877]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852]
private theorem hMF_o7 : cFastB 85 84 39 348 84 85 = 1879 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1879 = 43 := by decide +kernel
private theorem hML_o7 : buildCMid 85 84 39 348 (nmin (263 + 1) 84) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1879 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 263 85 84 39 = (416241, 63278794, 22845205) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 194 85 84 39 80 184 0 = 1125433 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 194 85 84 39 80 104 1125433 = 9172094 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 194 85 84 39 80 24 9172094 = 23027784 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 194 85 84 39 24 0 23027784 = 23487334 := by decide +kernel
private theorem hTR_o7 : triRankFastB 194 263 85 84 39 = 23487334 := by
  apply triRankFastB_of_chunk
  rw [show 263 + 1 = 80 + 184 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 184 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 263 85 84 39 348 7 43 cML_o7 rIL_o7 1879 40 393 0 0 = (1418851, 15608325) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 263 85 84 39 348 7 43 cML_o7 rIL_o7 1879 40 353 1418851 15608325 = (9928191, 143135355) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 263 85 84 39 348 7 43 cML_o7 rIL_o7 1879 40 313 9928191 143135355 = (24471147, 530399078) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 263 85 84 39 348 7 43 cML_o7 rIL_o7 1879 40 273 24471147 530399078 = (36632705, 1246416677) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 263 85 84 39 348 7 43 cML_o7 rIL_o7 1879 40 233 36632705 1246416677 = (45814485, 2147306597) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 263 85 84 39 348 7 43 cML_o7 rIL_o7 1879 40 193 45814485 2147306597 = (51989865, 2996497317) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 263 85 84 39 348 7 43 cML_o7 rIL_o7 1879 40 153 51989865 2996497317 = (55176521, 3556962042) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 263 85 84 39 348 7 43 cML_o7 rIL_o7 1879 40 113 55176521 3556962042 = (55945731, 3719973818) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 263 85 84 39 348 7 43 cML_o7 rIL_o7 1879 40 73 55945731 3719973818 = (55952096, 3721555883) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 263 85 84 39 348 7 43 cML_o7 rIL_o7 1879 40 33 55952096 3721555883 = (55952096, 3721555883) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 263 85 84 39 348 7 43 cML_o7 rIL_o7 1879 33 0 55952096 3721555883 = (55952096, 3721555883) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 263 85 84 39 348 7 = (55952096, 3721555883) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 85 + 348 = 40 + 393 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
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
private theorem row_o7_ok : rowCheck win13.lo win13.hi 1 (win13.ones 7) = true := by
  change rowCheck 2551 2700 1 ⟨194, 263, 85, 84, 39, 7, 5855⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win13.o8: S=197, D=267, w=86, t=85, u=41, g=8, A=198838
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1112, 1152, 1191, 1229, 1266, 1302, 1337, 1371, 1404, 1436, 1467, 1497, 1526, 1554, 1581, 1607, 1632, 1656, 1679, 1701, 1722, 1742, 1761, 1779, 1796, 1812, 1827, 1841, 1854, 1866, 1877, 1887, 1896, 1904, 1911, 1917, 1922, 1926, 1929]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917]
private theorem hMF_o8 : cFastB 86 85 41 353 85 86 = 1931 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1931 = 43 := by decide +kernel
private theorem hML_o8 : buildCMid 86 85 41 353 (nmin (267 + 1) 85) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1931 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 267 86 85 41 = (434518, 67034198, 24186715) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 197 86 85 41 80 188 0 = 1135224 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 197 86 85 41 80 108 1135224 = 9287770 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 197 86 85 41 80 28 9287770 = 24200893 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 197 86 85 41 28 0 24200893 = 24918498 := by decide +kernel
private theorem hTR_o8 : triRankFastB 197 267 86 85 41 = 24918498 := by
  apply triRankFastB_of_chunk
  rw [show 267 + 1 = 80 + 188 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 188 = 80 + 108 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 108 = 80 + 28 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 267 86 85 41 353 8 43 cML_o8 rIL_o8 1931 40 399 0 0 = (1436701, 17240893) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 267 86 85 41 353 8 43 cML_o8 rIL_o8 1931 40 359 1436701 17240893 = (10063491, 155133513) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 267 86 85 41 353 8 43 cML_o8 rIL_o8 1931 40 319 10063491 155133513 = (25173059, 568801321) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 267 86 85 41 353 8 43 cML_o8 rIL_o8 1931 40 279 25173059 568801321 = (37875244, 1327960554) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 267 86 85 41 353 8 43 cML_o8 rIL_o8 1931 40 239 37875244 1327960554 = (47513904, 2282651054) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 267 86 85 41 353 8 43 cML_o8 rIL_o8 1931 40 199 47513904 2282651054 = (54062964, 3189621554) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 267 86 85 41 353 8 43 cML_o8 rIL_o8 1931 40 159 54062964 3189621554 = (57533578, 3803915474) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 267 86 85 41 353 8 43 cML_o8 rIL_o8 1931 40 119 57533578 3803915474 = (58441398, 3997604162) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 267 86 85 41 353 8 43 cML_o8 rIL_o8 1931 40 79 58441398 3997604162 = (58454940, 4000980223) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 267 86 85 41 353 8 43 cML_o8 rIL_o8 1931 40 39 58454940 4000980223 = (58454940, 4000980223) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 267 86 85 41 353 8 43 cML_o8 rIL_o8 1931 39 0 58454940 4000980223 = (58454940, 4000980223) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 267 86 85 41 353 8 = (58454940, 4000980223) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 86 + 353 = 40 + 399 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 399 = 40 + 359 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 359 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win13.lo win13.hi 1 (win13.ones 8) = true := by
  change rowCheck 2551 2700 1 ⟨197, 267, 86, 85, 41, 8, 198838⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win13.o9: S=162, D=219, w=73, t=69, u=33, g=1, A=789
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 866, 898, 929, 959, 988, 1016, 1043, 1069, 1094, 1118, 1141, 1163, 1184, 1204, 1223, 1241, 1258, 1274, 1289, 1303, 1316, 1328, 1339, 1349, 1358, 1366, 1373, 1379]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366]
private theorem hMF_o9 : cFastB 73 69 33 292 69 73 = 1384 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1384 = 37 := by decide +kernel
private theorem hML_o9 : buildCMid 73 69 33 292 (nmin (219 + 1) 69) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1384 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 219 73 69 33 = (254309, 32297611, 11919732) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 162 73 69 33 80 140 0 = 1048555 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 162 73 69 33 80 60 1048555 = 8037487 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 162 73 69 33 60 0 8037487 = 11989914 := by decide +kernel
private theorem hTR_o9 : triRankFastB 162 219 73 69 33 = 11989914 := by
  apply triRankFastB_of_chunk
  rw [show 219 + 1 = 80 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 140 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 219 73 69 33 292 1 37 cML_o9 rIL_o9 1384 40 325 0 0 = (1192751, 5970837) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 219 73 69 33 292 1 37 cML_o9 rIL_o9 1384 40 285 1192751 5970837 = (8050699, 69283890) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 219 73 69 33 292 1 37 cML_o9 rIL_o9 1384 40 245 8050699 69283890 = (16861480, 283469244) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 219 73 69 33 292 1 37 cML_o9 rIL_o9 1384 40 205 16861480 283469244 = (23763470, 682004495) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 219 73 69 33 292 1 37 cML_o9 rIL_o9 1384 40 165 23763470 682004495 = (28456150, 1137046035) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 219 73 69 33 292 1 37 cML_o9 rIL_o9 1384 40 125 28456150 1137046035 = (30941756, 1473194445) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 219 73 69 33 292 1 37 cML_o9 rIL_o9 1384 40 85 30941756 1473194445 = (31563986, 1579288684) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 219 73 69 33 292 1 37 cML_o9 rIL_o9 1384 40 45 31563986 1579288684 = (31569106, 1580340892) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 219 73 69 33 292 1 37 cML_o9 rIL_o9 1384 40 5 31569106 1580340892 = (31569106, 1580340892) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 219 73 69 33 292 1 37 cML_o9 rIL_o9 1384 5 0 31569106 1580340892 = (31569106, 1580340892) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 219 73 69 33 292 1 = (31569106, 1580340892) := by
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
private theorem row_o9_ok : rowCheck win13.lo win13.hi 1 (win13.ones 9) = true := by
  change rowCheck 2551 2700 1 ⟨162, 219, 73, 69, 33, 1, 789⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win13.h0: S=42, D=57, w=17, t=17, u=8, g=1, A=78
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
private theorem row_h0_ok : rowCheck win13.lo win13.hi 2 (win13.h0) = true := by
  change rowCheck 2551 2700 2 ⟨42, 57, 17, 17, 8, 1, 78⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win13.h1: S=125, D=170, w=55, t=55, u=25, g=16, A=169
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782]
private theorem hMF_h1 : cFastB 55 55 25 225 55 55 = 806 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 55 55 25 225 (nmin (170 + 1) 55) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 806 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 170 55 55 25 = (115661, 11366615, 4096885) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 125 55 55 25 80 91 0 = 748110 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 125 55 55 25 80 11 748110 = 4163669 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 125 55 55 25 11 0 4163669 = 4197274 := by decide +kernel
private theorem hTR_h1 : triRankFastB 125 170 55 55 25 = 4197274 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 170 55 55 25 225 16 28 cML_h1 rIL_h1 806 40 240 0 0 = (811951, 16256406) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 170 55 55 25 225 16 28 cML_h1 rIL_h1 806 40 200 811951 16256406 = (4148528, 116433157) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 170 55 55 25 225 16 28 cML_h1 rIL_h1 806 40 160 4148528 116433157 = (6633088, 278129137) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 170 55 55 25 225 16 28 cML_h1 rIL_h1 806 40 120 6633088 278129137 = (7828129, 401956932) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 170 55 55 25 225 16 28 cML_h1 rIL_h1 806 40 80 7828129 401956932 = (7976959, 422340977) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 170 55 55 25 225 16 28 cML_h1 rIL_h1 806 40 40 7976959 422340977 = (7976959, 422340977) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 170 55 55 25 225 16 28 cML_h1 rIL_h1 806 40 0 7976959 422340977 = (7976959, 422340977) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 170 55 55 25 225 16 = (7976959, 422340977) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 55 + 225 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win13.lo win13.hi 2 (win13.h1) = true := by
  change rowCheck 2551 2700 2 ⟨125, 170, 55, 55, 25, 16, 169⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win13_ok : windowCheck win13 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
