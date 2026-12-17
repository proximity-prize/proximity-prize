import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win18.o0: S=111, D=151, w=48, t=48, u=22, g=0, A=87010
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
private theorem row_o0_ok : rowCheck win18.lo win18.hi 1 (win18.ones 0) = true := by
  change rowCheck 3201 3300 1 ⟨111, 151, 48, 48, 22, 0, 87010⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win18.o1: S=126, D=171, w=55, t=54, u=26, g=1, A=184593
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781]
private theorem hMF_o1 : cFastB 55 54 26 226 54 55 = 809 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 809 = 28 := by decide +kernel
private theorem hML_o1 : buildCMid 55 54 26 226 (nmin (171 + 1) 54) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 809 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 171 55 54 26 = (116928, 11548584, 4150683) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 126 55 54 26 80 92 0 = 750541 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 126 55 54 26 80 12 750541 = 4251498 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 126 55 54 26 12 0 4251498 = 4294359 := by decide +kernel
private theorem hTR_o1 : triRankFastB 126 171 55 54 26 = 4294359 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 171 55 54 26 226 1 28 cML_o1 rIL_o1 809 40 241 0 0 = (907151, 4550565) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 171 55 54 26 226 1 28 cML_o1 rIL_o1 809 40 201 907151 4550565 = (4829271, 50583433) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 171 55 54 26 226 1 28 cML_o1 rIL_o1 809 40 161 4829271 50583433 = (8218473, 180992358) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 171 55 54 26 226 1 28 cML_o1 rIL_o1 809 40 121 8218473 180992358 = (10326133, 343362098) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 171 55 54 26 226 1 28 cML_o1 rIL_o1 809 40 81 10326133 343362098 = (11162613, 438658671) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 171 55 54 26 226 1 28 cML_o1 rIL_o1 809 40 41 11162613 438658671 = (11221227, 447176869) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 171 55 54 26 226 1 28 cML_o1 rIL_o1 809 40 1 11221227 447176869 = (11221227, 447176869) := by decide +kernel
private theorem hPK_o1_7 : pluckerChunk 171 55 54 26 226 1 28 cML_o1 rIL_o1 809 1 0 11221227 447176869 = (11221227, 447176869) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 171 55 54 26 226 1 = (11221227, 447176869) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 55 + 226 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_6]
  exact hPK_o1_7
private theorem row_o1_ok : rowCheck win18.lo win18.hi 1 (win18.ones 1) = true := by
  change rowCheck 3201 3300 1 ⟨126, 171, 55, 54, 26, 1, 184593⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win18.o2: S=144, D=196, w=62, t=59, u=29, g=2, A=87010
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983]
private theorem hMF_o2 : cFastB 62 59 29 258 59 62 = 1014 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 1014 = 31 := by decide +kernel
private theorem hML_o2 : buildCMid 62 59 29 258 (nmin (196 + 1) 59) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 1014 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 196 62 59 29 = (168502, 19025550, 6733131) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 144 62 59 29 80 117 0 = 787528 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 144 62 59 29 80 37 787528 = 6005753 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 144 62 59 29 37 0 6005753 = 7064733 := by decide +kernel
private theorem hTR_o2 : triRankFastB 144 196 62 59 29 = 7064733 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 196 62 59 29 258 2 31 cML_o2 rIL_o2 1014 40 280 0 0 = (1049951, 6310652) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 196 62 59 29 258 2 31 cML_o2 rIL_o2 1014 40 240 1049951 6310652 = (6327640, 67021885) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 196 62 59 29 258 2 31 cML_o2 rIL_o2 1014 40 200 6327640 67021885 = (11634580, 249727559) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 196 62 59 29 258 2 31 cML_o2 rIL_o2 1014 40 160 11634580 249727559 = (15365820, 520118239) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 196 62 59 29 258 2 31 cML_o2 rIL_o2 1014 40 120 15365820 520118239 = (17474736, 754519103) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 196 62 59 29 258 2 31 cML_o2 rIL_o2 1014 40 80 17474736 754519103 = (18091946, 845067418) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 196 62 59 29 258 2 31 cML_o2 rIL_o2 1014 40 40 18091946 845067418 = (18102935, 847040103) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 196 62 59 29 258 2 31 cML_o2 rIL_o2 1014 40 0 18102935 847040103 = (18102935, 847040103) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 196 62 59 29 258 2 = (18102935, 847040103) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 62 + 258 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win18.lo win18.hi 1 (win18.ones 2) = true := by
  change rowCheck 3201 3300 1 ⟨144, 196, 62, 59, 29, 2, 87010⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win18.o3: S=156, D=212, w=67, t=67, u=32, g=3, A=19407
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 692, 723, 753, 782, 810, 837, 863, 888, 912, 935, 957, 978, 998, 1017, 1035, 1052, 1068, 1083, 1097, 1110, 1122, 1133, 1143, 1152, 1160, 1167, 1173, 1178, 1182, 1185, 1187]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172]
private theorem hMF_o3 : cFastB 67 67 32 279 67 67 = 1188 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1188 = 34 := by decide +kernel
private theorem hML_o3 : buildCMid 67 67 32 279 (nmin (212 + 1) 67) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1188 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 212 67 67 32 = (213246, 26057988, 9245632) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 156 67 67 32 80 133 0 = 856995 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 156 67 67 32 80 53 856995 = 6895265 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 156 67 67 32 53 0 6895265 = 9692633 := by decide +kernel
private theorem hTR_o3 : triRankFastB 156 212 67 67 32 = 9692633 := by
  apply triRankFastB_of_chunk
  rw [show 212 + 1 = 80 + 133 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 133 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 212 67 67 32 279 3 34 cML_o3 rIL_o3 1188 40 306 0 0 = (1139201, 7982938) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 212 67 67 32 279 3 34 cML_o3 rIL_o3 1188 40 266 1139201 7982938 = (7349559, 81324622) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 212 67 67 32 279 3 34 cML_o3 rIL_o3 1188 40 226 7349559 81324622 = (14326040, 304873784) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 212 67 67 32 279 3 34 cML_o3 rIL_o3 1188 40 186 14326040 304873784 = (19502094, 662705952) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 212 67 67 32 279 3 34 cML_o3 rIL_o3 1188 40 146 19502094 662705952 = (22777414, 1017395752) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 212 67 67 32 279 3 34 cML_o3 rIL_o3 1188 40 106 22777414 1017395752 = (24185903, 1222581149) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 212 67 67 32 279 3 34 cML_o3 rIL_o3 1188 40 66 24185903 1222581149 = (24345679, 1251097202) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 212 67 67 32 279 3 34 cML_o3 rIL_o3 1188 40 26 24345679 1251097202 = (24345679, 1251097202) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 212 67 67 32 279 3 34 cML_o3 rIL_o3 1188 26 0 24345679 1251097202 = (24345679, 1251097202) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 212 67 67 32 279 3 = (24345679, 1251097202) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 67 + 279 = 40 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 306 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win18.lo win18.hi 1 (win18.ones 3) = true := by
  change rowCheck 3201 3300 1 ⟨156, 212, 67, 67, 32, 3, 19407⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win18.o4: S=172, D=234, w=75, t=74, u=35, g=4, A=7293
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 881, 915, 948, 980, 1011, 1041, 1070, 1098, 1125, 1151, 1176, 1200, 1223, 1245, 1266, 1286, 1305, 1323, 1340, 1356, 1371, 1385, 1398, 1410, 1421, 1431, 1440, 1448, 1455, 1461, 1466, 1470, 1473]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452]
private theorem hMF_o4 : cFastB 75 74 35 309 74 75 = 1475 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1475 = 38 := by decide +kernel
private theorem hML_o4 : buildCMid 75 74 35 309 (nmin (234 + 1) 74) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1475 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 234 75 74 35 = (291350, 39364800, 14120550) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 172 75 74 35 80 155 0 = 963866 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 172 75 74 35 80 75 963866 = 7919220 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 172 75 74 35 75 0 7919220 = 14536620 := by decide +kernel
private theorem hTR_o4 : triRankFastB 172 234 75 74 35 = 14536620 := by
  apply triRankFastB_of_chunk
  rw [show 234 + 1 = 80 + 155 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 155 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 234 75 74 35 309 4 38 cML_o4 rIL_o4 1475 40 344 0 0 = (1264151, 10118358) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 234 75 74 35 309 4 38 cML_o4 rIL_o4 1475 40 304 1264151 10118358 = (8677861, 100059600) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 234 75 74 35 309 4 38 cML_o4 rIL_o4 1475 40 264 8677861 100059600 = (18660239, 379780580) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 234 75 74 35 309 4 38 cML_o4 rIL_o4 1475 40 224 18660239 379780580 = (26540594, 874572838) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 234 75 74 35 309 4 38 cML_o4 rIL_o4 1475 40 184 26540594 874572838 = (32064934, 1439068738) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 234 75 74 35 309 4 38 cML_o4 rIL_o4 1475 40 144 32064934 1439068738 = (35229864, 1885048587) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 234 75 74 35 309 4 38 cML_o4 rIL_o4 1475 40 104 35229864 1885048587 = (36245874, 2065173412) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 234 75 74 35 309 4 38 cML_o4 rIL_o4 1475 40 64 36245874 2065173412 = (36284913, 2073401116) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 234 75 74 35 309 4 38 cML_o4 rIL_o4 1475 40 24 36284913 2073401116 = (36284913, 2073401116) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 234 75 74 35 309 4 38 cML_o4 rIL_o4 1475 24 0 36284913 2073401116 = (36284913, 2073401116) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 234 75 74 35 309 4 = (36284913, 2073401116) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 75 + 309 = 40 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 344 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win18.lo win18.hi 1 (win18.ones 4) = true := by
  change rowCheck 3201 3300 1 ⟨172, 234, 75, 74, 35, 4, 7293⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win18.o5: S=187, D=254, w=82, t=82, u=38, g=5, A=5814
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1052, 1089, 1125, 1160, 1194, 1227, 1259, 1290, 1320, 1349, 1377, 1404, 1430, 1455, 1479, 1502, 1524, 1545, 1565, 1584, 1602, 1619, 1635, 1650, 1664, 1677, 1689, 1700, 1710, 1719, 1727, 1734, 1740, 1745, 1749, 1752, 1754]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719]
private theorem hMF_o5 : cFastB 82 82 38 336 82 82 = 1755 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1755 = 41 := by decide +kernel
private theorem hML_o5 : buildCMid 82 82 38 336 (nmin (254 + 1) 82) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1755 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 254 82 82 38 = (375570, 55137420, 19901570) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 187 82 82 38 80 175 0 = 1074079 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 187 82 82 38 80 95 1074079 = 8795445 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 187 82 82 38 80 15 8795445 = 20259595 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 187 82 82 38 15 0 20259595 = 20379615 := by decide +kernel
private theorem hTR_o5 : triRankFastB 187 254 82 82 38 = 20379615 := by
  apply triRankFastB_of_chunk
  rw [show 254 + 1 = 80 + 175 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 175 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 254 82 82 38 336 5 41 cML_o5 rIL_o5 1755 40 378 0 0 = (1377201, 12396900) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 254 82 82 38 336 5 41 cML_o5 rIL_o5 1755 40 338 1377201 12396900 = (9611844, 119395835) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 254 82 82 38 336 5 41 cML_o5 rIL_o5 1755 40 298 9611844 119395835 = (22832254, 454150219) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 254 82 82 38 336 5 41 cML_o5 rIL_o5 1755 40 258 22832254 454150219 = (33745606, 1082749834) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 254 82 82 38 336 5 41 cML_o5 rIL_o5 1755 40 218 33745606 1082749834 = (41874026, 1869740294) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 254 82 82 38 336 5 41 cML_o5 rIL_o5 1755 40 178 41874026 1869740294 = (47194446, 2593772354) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 254 82 82 38 336 5 41 cML_o5 rIL_o5 1755 40 138 47194446 2593772354 = (49747036, 3038058488) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 254 82 82 38 336 5 41 cML_o5 rIL_o5 1755 40 98 49747036 3038058488 = (50233036, 3139670327) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 254 82 82 38 336 5 41 cML_o5 rIL_o5 1755 40 58 50233036 3139670327 = (50233186, 3139707693) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 254 82 82 38 336 5 41 cML_o5 rIL_o5 1755 40 18 50233186 3139707693 = (50233186, 3139707693) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 254 82 82 38 336 5 41 cML_o5 rIL_o5 1755 18 0 50233186 3139707693 = (50233186, 3139707693) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 254 82 82 38 336 5 = (50233186, 3139707693) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 82 + 336 = 40 + 378 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 378 = 40 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 338 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win18.lo win18.hi 1 (win18.ones 5) = true := by
  change rowCheck 3201 3300 1 ⟨187, 254, 82, 82, 38, 5, 5814⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win18.o6: S=202, D=274, w=88, t=88, u=42, g=6, A=5662
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1160, 1201, 1241, 1280, 1318, 1355, 1391, 1426, 1460, 1493, 1525, 1556, 1586, 1615, 1643, 1670, 1696, 1721, 1745, 1768, 1790, 1811, 1831, 1850, 1868, 1885, 1901, 1916, 1930, 1943, 1955, 1966, 1976, 1985, 1993, 2000, 2006, 2011, 2015, 2018, 2020]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007]
private theorem hMF_o6 : cFastB 88 88 42 362 88 88 = 2021 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2021 = 44 := by decide +kernel
private theorem hML_o6 : buildCMid 88 88 42 362 (nmin (274 + 1) 88) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2021 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 274 88 88 42 = (466851, 73887760, 26602853) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 202 88 88 42 80 195 0 = 1145097 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 202 88 88 42 80 115 1145097 = 9439031 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 202 88 88 42 80 35 9439031 = 26058568 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 202 88 88 42 35 0 26058568 = 27429973 := by decide +kernel
private theorem hTR_o6 : triRankFastB 202 274 88 88 42 = 27429973 := by
  apply triRankFastB_of_chunk
  rw [show 274 + 1 = 80 + 195 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 195 = 80 + 115 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 115 = 80 + 35 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 274 88 88 42 362 6 44 cML_o6 rIL_o6 2021 40 410 0 0 = (1490251, 14901542) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 274 88 88 42 362 6 44 cML_o6 rIL_o6 2021 40 370 1490251 14901542 = (10469391, 140404632) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 274 88 88 42 362 6 44 cML_o6 rIL_o6 2021 40 330 10469391 140404632 = (26934041, 533078692) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 274 88 88 42 362 6 44 cML_o6 rIL_o6 2021 40 290 26934041 533078692 = (41213579, 1298770066) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 274 88 88 42 362 6 44 cML_o6 rIL_o6 2021 40 250 41213579 1298770066 = (52323719, 2325165866) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 274 88 88 42 362 6 44 cML_o6 rIL_o6 2021 40 210 52323719 2325165866 = (60200259, 3364067266) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 274 88 88 42 362 6 44 cML_o6 rIL_o6 2021 40 170 60200259 3364067266 = (64844460, 4157030300) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 274 88 88 42 362 6 44 cML_o6 rIL_o6 2021 40 130 64844460 4157030300 = (66531150, 4507636897) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 274 88 88 42 362 6 44 cML_o6 rIL_o6 2021 40 90 66531150 4507636897 = (66659603, 4538741845) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 274 88 88 42 362 6 44 cML_o6 rIL_o6 2021 40 50 66659603 4538741845 = (66659603, 4538741845) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 274 88 88 42 362 6 44 cML_o6 rIL_o6 2021 40 10 66659603 4538741845 = (66659603, 4538741845) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 274 88 88 42 362 6 44 cML_o6 rIL_o6 2021 10 0 66659603 4538741845 = (66659603, 4538741845) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 274 88 88 42 362 6 = (66659603, 4538741845) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 88 + 362 = 40 + 410 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 410 = 40 + 370 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 370 = 40 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 330 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win18.lo win18.hi 1 (win18.ones 6) = true := by
  change rowCheck 3201 3300 1 ⟨202, 274, 88, 88, 42, 6, 5662⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win18.o7: S=214, D=291, w=93, t=93, u=44, g=7, A=6711
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1304, 1347, 1389, 1430, 1470, 1509, 1547, 1584, 1620, 1655, 1689, 1722, 1754, 1785, 1815, 1844, 1872, 1899, 1925, 1950, 1974, 1997, 2019, 2040, 2060, 2079, 2097, 2114, 2130, 2145, 2159, 2172, 2184, 2195, 2205, 2214, 2222, 2229, 2235, 2240, 2244, 2247, 2249]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220]
private theorem hMF_o7 : cFastB 93 93 44 384 93 93 = 2250 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2250 = 47 := by decide +kernel
private theorem hML_o7 : buildCMid 93 93 44 384 (nmin (291 + 1) 93) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2250 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 291 93 93 44 = (552375, 92789250, 33262935) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 214 93 93 44 80 212 0 = 1162744 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 214 93 93 44 80 132 1162744 = 9768725 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 214 93 93 44 80 52 9768725 = 29943218 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 214 93 93 44 52 0 29943218 = 34288050 := by decide +kernel
private theorem hTR_o7 : triRankFastB 214 291 93 93 44 = 34288050 := by
  apply triRankFastB_of_chunk
  rw [show 291 + 1 = 80 + 212 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 212 = 80 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 132 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 291 93 93 44 384 7 47 cML_o7 rIL_o7 2250 40 437 0 0 = (1585451, 17436417) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 291 93 93 44 384 7 47 cML_o7 rIL_o7 2250 40 397 1585451 17436417 = (11190991, 161192247) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 291 93 93 44 384 7 47 cML_o7 rIL_o7 2250 40 357 11190991 161192247 = (30387299, 608864548) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 291 93 93 44 384 7 47 cML_o7 rIL_o7 2250 40 317 30387299 608864548 = (47846401, 1498199276) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 291 93 93 44 384 7 47 cML_o7 rIL_o7 2250 40 277 47846401 1498199276 = (61828635, 2744075282) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 291 93 93 44 384 7 47 cML_o7 rIL_o7 2250 40 237 61828635 2744075282 = (72210995, 4080723582) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 291 93 93 44 384 7 47 cML_o7 rIL_o7 2250 40 197 72210995 4080723582 = (78993355, 5220160682) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 291 93 93 44 384 7 47 cML_o7 rIL_o7 2250 40 157 78993355 5220160682 = (82253286, 5891941988) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 291 93 93 44 384 7 47 cML_o7 rIL_o7 2250 40 117 82253286 5891941988 = (82926316, 6054826373) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 291 93 93 44 384 7 47 cML_o7 rIL_o7 2250 40 77 82926316 6054826373 = (82927715, 6055220084) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 291 93 93 44 384 7 47 cML_o7 rIL_o7 2250 40 37 82927715 6055220084 = (82927715, 6055220084) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 291 93 93 44 384 7 47 cML_o7 rIL_o7 2250 37 0 82927715 6055220084 = (82927715, 6055220084) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 291 93 93 44 384 7 = (82927715, 6055220084) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 93 + 384 = 40 + 437 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 437 = 40 + 397 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 397 = 40 + 357 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 357 = 40 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 317 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win18.lo win18.hi 1 (win18.ones 7) = true := by
  change rowCheck 3201 3300 1 ⟨214, 291, 93, 93, 44, 7, 6711⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win18.o8: S=218, D=296, w=95, t=94, u=44, g=8, A=124712
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1350, 1394, 1437, 1479, 1520, 1560, 1599, 1637, 1674, 1710, 1745, 1779, 1812, 1844, 1875, 1905, 1934, 1962, 1989, 2015, 2040, 2064, 2087, 2109, 2130, 2150, 2169, 2187, 2204, 2220, 2235, 2249, 2262, 2274, 2285, 2295, 2304, 2312, 2319, 2325, 2330, 2334, 2337]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293]
private theorem hMF_o8 : cFastB 95 94 44 391 94 95 = 2339 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2339 = 48 := by decide +kernel
private theorem hML_o8 : buildCMid 95 94 44 391 (nmin (296 + 1) 94) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2339 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 296 95 94 44 = (583628, 99772429, 35847820) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 218 95 94 44 80 217 0 = 1209831 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 218 95 94 44 80 137 1209831 = 10054518 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 218 95 94 44 80 57 10054518 = 31296503 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 218 95 94 44 57 0 31296503 = 36952413 := by decide +kernel
private theorem hTR_o8 : triRankFastB 218 296 95 94 44 = 36952413 := by
  apply triRankFastB_of_chunk
  rw [show 296 + 1 = 80 + 217 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 217 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 296 95 94 44 391 8 48 cML_o8 rIL_o8 2339 40 446 0 0 = (1609251, 19306824) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 296 95 94 44 391 8 48 cML_o8 rIL_o8 2339 40 406 1609251 19306824 = (11371391, 175143194) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 296 95 94 44 391 8 48 cML_o8 rIL_o8 2339 40 366 11371391 175143194 = (31403401, 654631053) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 296 95 94 44 391 8 48 cML_o8 rIL_o8 2339 40 326 31403401 654631053 = (49915951, 1601329313) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 296 95 94 44 391 8 48 cML_o8 rIL_o8 2339 40 286 49915951 1601329313 = (64824709, 2931103261) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 296 95 94 44 391 8 48 cML_o8 rIL_o8 2339 40 246 64824709 2931103261 = (75991249, 4370067081) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 296 95 94 44 391 8 48 cML_o8 rIL_o8 2339 40 206 75991249 4370067081 = (83415389, 5618853301) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 296 95 94 44 391 8 48 cML_o8 rIL_o8 2339 40 166 83415389 5618853301 = (87150015, 6390065242) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 296 95 94 44 391 8 48 cML_o8 rIL_o8 2339 40 126 87150015 6390065242 = (88039045, 6606095391) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 296 95 94 44 391 8 48 cML_o8 rIL_o8 2339 40 86 88039045 6606095391 = (88046865, 6608289905) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 296 95 94 44 391 8 48 cML_o8 rIL_o8 2339 40 46 88046865 6608289905 = (88046865, 6608289905) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 296 95 94 44 391 8 48 cML_o8 rIL_o8 2339 40 6 88046865 6608289905 = (88046865, 6608289905) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 296 95 94 44 391 8 48 cML_o8 rIL_o8 2339 6 0 88046865 6608289905 = (88046865, 6608289905) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 296 95 94 44 391 8 = (88046865, 6608289905) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 95 + 391 = 40 + 446 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 446 = 40 + 406 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 406 = 40 + 366 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 366 = 40 + 326 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 326 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win18.lo win18.hi 1 (win18.ones 8) = true := by
  change rowCheck 3201 3300 1 ⟨218, 296, 95, 94, 44, 8, 124712⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win18.o9: S=173, D=235, w=76, t=76, u=37, g=1, A=795
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 854, 890, 925, 959, 992, 1024, 1055, 1085, 1114, 1142, 1169, 1195, 1220, 1244, 1267, 1289, 1310, 1330, 1349, 1367, 1384, 1400, 1415, 1429, 1442, 1454, 1465, 1475, 1484, 1492, 1499, 1505, 1510, 1514, 1517, 1519]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518]
private theorem hMF_o9 : cFastB 76 76 37 311 76 76 = 1520 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1520 = 38 := by decide +kernel
private theorem hML_o9 : buildCMid 76 76 37 311 (nmin (235 + 1) 76) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1520 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 235 76 76 37 = (300960, 40888380, 14809398) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 173 76 76 37 80 156 0 = 1011630 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 173 76 76 37 80 76 1011630 = 8186339 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 173 76 76 37 76 0 8186339 = 15108039 := by decide +kernel
private theorem hTR_o9 : triRankFastB 173 235 76 76 37 = 15108039 := by
  apply triRankFastB_of_chunk
  rw [show 235 + 1 = 80 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 156 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 235 76 76 37 311 1 38 cML_o9 rIL_o9 1520 40 347 0 0 = (1287951, 6444261) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 235 76 76 37 311 1 38 cML_o9 rIL_o9 1520 40 307 1287951 6444261 = (8893113, 75318087) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 235 76 76 37 311 1 38 cML_o9 rIL_o9 1520 40 267 8893113 75318087 = (19567918, 313264819) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 235 76 76 37 311 1 38 cML_o9 rIL_o9 1520 40 227 19567918 313264819 = (28253234, 782473575) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 235 76 76 37 311 1 38 cML_o9 rIL_o9 1520 40 187 28253234 782473575 = (34523954, 1366775135) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 235 76 76 37 311 1 38 cML_o9 rIL_o9 1520 40 147 34523954 1366775135 = (38362740, 1873928525) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 235 76 76 37 311 1 38 cML_o9 rIL_o9 1520 40 107 38362740 1873928525 = (39886050, 2131550718) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 235 76 76 37 311 1 38 cML_o9 rIL_o9 1520 40 67 39886050 2131550718 = (40030595, 2160790486) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 235 76 76 37 311 1 38 cML_o9 rIL_o9 1520 40 27 40030595 2160790486 = (40030595, 2160790486) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 235 76 76 37 311 1 38 cML_o9 rIL_o9 1520 27 0 40030595 2160790486 = (40030595, 2160790486) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 235 76 76 37 311 1 = (40030595, 2160790486) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 76 + 311 = 40 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 347 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win18.lo win18.hi 1 (win18.ones 9) = true := by
  change rowCheck 3201 3300 1 ⟨173, 235, 76, 76, 37, 1, 795⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win18.h0: S=36, D=49, w=15, t=15, u=6, g=1, A=72
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_h0 : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 70 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 49 15 15 6 = (2975, 83615, 28000) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 36 15 15 6 50 0 0 = 31933 := by decide +kernel
private theorem hTR_h0 : triRankFastB 36 49 15 15 6 = 31933 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 49 15 15 6 64 1 8 cML_h0 rIL_h0 70 40 39 0 0 = (66178, 653694) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 49 15 15 6 64 1 8 cML_h0 rIL_h0 70 39 0 66178 653694 = (76510, 981611) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 49 15 15 6 64 1 = (76510, 981611) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 15 + 64 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win18.lo win18.hi 2 (win18.h0) = true := by
  change rowCheck 3201 3300 2 ⟨36, 49, 15, 15, 6, 1, 72⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win18.h1: S=108, D=147, w=48, t=48, u=22, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607]
private theorem hMF_h1 : cFastB 48 48 22 195 48 48 = 621 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_h1 : buildCMid 48 48 22 195 (nmin (147 + 1) 48) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 621 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 147 48 48 22 = (77004, 6551343, 2379166) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 108 48 48 22 80 68 0 = 670324 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 108 48 48 22 68 0 670324 = 2410678 := by decide +kernel
private theorem hTR_h1 : triRankFastB 108 147 48 48 22 = 2410678 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 147 48 48 22 195 12 24 cML_h1 rIL_h1 621 40 203 0 0 = (698901, 11202861) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 147 48 48 22 195 12 24 cML_h1 rIL_h1 621 40 163 698901 11202861 = (2968318, 77092763) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 147 48 48 22 195 12 24 cML_h1 rIL_h1 621 40 123 2968318 77092763 = (4355418, 168783583) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 147 48 48 22 195 12 24 cML_h1 rIL_h1 621 40 83 4355418 168783583 = (4772331, 211314782) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 147 48 48 22 195 12 24 cML_h1 rIL_h1 621 40 43 4772331 211314782 = (4775191, 211702747) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 147 48 48 22 195 12 24 cML_h1 rIL_h1 621 40 3 4775191 211702747 = (4775191, 211702747) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 147 48 48 22 195 12 24 cML_h1 rIL_h1 621 3 0 4775191 211702747 = (4775191, 211702747) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 147 48 48 22 195 12 = (4775191, 211702747) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 48 + 195 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win18.lo win18.hi 2 (win18.h1) = true := by
  change rowCheck 3201 3300 2 ⟨108, 147, 48, 48, 22, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win18_ok : windowCheck win18 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
