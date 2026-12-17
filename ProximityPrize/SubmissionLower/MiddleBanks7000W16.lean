import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win16.o0: S=111, D=151, w=48, t=48, u=22, g=0, A=80469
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
private theorem row_o0_ok : rowCheck win16.lo win16.hi 1 (win16.ones 0) = true := by
  change rowCheck 2961 3080 1 ⟨111, 151, 48, 48, 22, 0, 80469⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win16.o1: S=125, D=170, w=54, t=54, u=25, g=1, A=90122
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753]
private theorem hMF_o1 : cFastB 54 54 25 224 54 54 = 780 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 54 54 25 224 (nmin (170 + 1) 54) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 780 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 170 54 54 25 = (112320, 11012365, 3913130) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 125 54 54 25 80 91 0 = 715360 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 125 54 54 25 80 11 715360 = 4055516 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 125 54 54 25 11 0 4055516 = 4089121 := by decide +kernel
private theorem hTR_o1 : triRankFastB 125 170 54 54 25 = 4089121 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 170 54 54 25 224 1 27 cML_o1 rIL_o1 780 40 238 0 0 = (901201, 4520976) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 170 54 54 25 224 1 27 cML_o1 rIL_o1 780 40 198 901201 4520976 = (4698202, 50128217) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 170 54 54 25 224 1 27 cML_o1 rIL_o1 780 40 158 4698202 50128217 = (7915981, 177259265) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 170 54 54 25 224 1 27 cML_o1 rIL_o1 780 40 118 7915981 177259265 = (9895621, 331958225) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 170 54 54 25 224 1 27 cML_o1 rIL_o1 780 40 78 9895621 331958225 = (10653516, 419006524) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 170 54 54 25 224 1 27 cML_o1 rIL_o1 780 40 38 10653516 419006524 = (10698033, 425512392) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 170 54 54 25 224 1 27 cML_o1 rIL_o1 780 38 0 10698033 425512392 = (10698033, 425512392) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 170 54 54 25 224 1 = (10698033, 425512392) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 54 + 224 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win16.lo win16.hi 1 (win16.ones 1) = true := by
  change rowCheck 2961 3080 1 ⟨125, 170, 54, 54, 25, 1, 90122⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win16.o2: S=140, D=190, w=60, t=59, u=29, g=2, A=45061
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 554, 582, 609, 635, 660, 684, 707, 729, 750, 770, 789, 807, 824, 840, 855, 869, 882, 894, 905, 915, 924, 932, 939, 945, 950, 954, 957]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952]
private theorem hMF_o2 : cFastB 60 59 29 250 59 60 = 959 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 959 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 60 59 29 250 (nmin (190 + 1) 59) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 959 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 190 60 59 29 = (154429, 16908345, 5992605) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 140 60 59 29 80 111 0 = 784557 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 140 60 59 29 80 31 784557 = 5676261 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 140 60 59 29 31 0 5676261 = 6317231 := by decide +kernel
private theorem hTR_o2 : triRankFastB 140 190 60 59 29 = 6317231 := by
  apply triRankFastB_of_chunk
  rw [show 190 + 1 = 80 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 111 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 190 60 59 29 250 2 30 cML_o2 rIL_o2 959 40 270 0 0 = (1014251, 6097418) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 190 60 59 29 250 2 30 cML_o2 rIL_o2 959 40 230 1014251 6097418 = (5942326, 64399803) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 190 60 59 29 250 2 30 cML_o2 rIL_o2 959 40 190 5942326 64399803 = (10698335, 235798767) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 190 60 59 29 250 2 30 cML_o2 rIL_o2 959 40 150 10698335 235798767 = (13952875, 477791847) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 190 60 59 29 250 2 30 cML_o2 rIL_o2 959 40 110 13952875 477791847 = (15673981, 671817067) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 190 60 59 29 250 2 30 cML_o2 rIL_o2 959 40 70 15673981 671817067 = (16065831, 729480318) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 190 60 59 29 250 2 30 cML_o2 rIL_o2 959 40 30 16065831 729480318 = (16066545, 729610512) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 190 60 59 29 250 2 30 cML_o2 rIL_o2 959 30 0 16066545 729610512 = (16066545, 729610512) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 190 60 59 29 250 2 = (16066545, 729610512) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 60 + 250 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win16.lo win16.hi 1 (win16.ones 2) = true := by
  change rowCheck 2961 3080 1 ⟨140, 190, 60, 59, 29, 2, 45061⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win16.o3: S=153, D=208, w=66, t=66, u=31, g=3, A=13830
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 687, 717, 746, 774, 801, 827, 852, 876, 899, 921, 942, 962, 981, 999, 1016, 1032, 1047, 1061, 1074, 1086, 1097, 1107, 1116, 1124, 1131, 1137, 1142, 1146, 1149, 1151]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138]
private theorem hMF_o3 : cFastB 66 66 31 274 66 66 = 1152 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1152 = 33 := by decide +kernel
private theorem hML_o3 : buildCMid 66 66 31 274 (nmin (208 + 1) 66) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1152 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 208 66 66 31 = (202752, 24320352, 8650688) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 153 66 66 31 80 129 0 = 850066 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 153 66 66 31 80 49 850066 = 6746871 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 153 66 66 31 49 0 6746871 = 9028635 := by decide +kernel
private theorem hTR_o3 : triRankFastB 153 208 66 66 31 = 9028635 := by
  apply triRankFastB_of_chunk
  rw [show 208 + 1 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 208 66 66 31 274 3 33 cML_o3 rIL_o3 1152 40 300 0 0 = (1115401, 7816982) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 208 66 66 31 274 3 33 cML_o3 rIL_o3 1152 40 260 1115401 7816982 = (7104983, 79417558) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 208 66 66 31 274 3 33 cML_o3 rIL_o3 1152 40 220 7104983 79417558 = (13666773, 295293210) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 208 66 66 31 274 3 33 cML_o3 rIL_o3 1152 40 180 13666773 295293210 = (18469998, 632792627) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 208 66 66 31 274 3 33 cML_o3 rIL_o3 1152 40 140 18469998 632792627 = (21430038, 956418667) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 208 66 66 31 274 3 33 cML_o3 rIL_o3 1152 40 100 21430038 956418667 = (22599747, 1127594675) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 208 66 66 31 274 3 33 cML_o3 rIL_o3 1152 40 60 22599747 1127594675 = (22694647, 1144559421) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 208 66 66 31 274 3 33 cML_o3 rIL_o3 1152 40 20 22694647 1144559421 = (22694647, 1144559421) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 208 66 66 31 274 3 33 cML_o3 rIL_o3 1152 20 0 22694647 1144559421 = (22694647, 1144559421) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 208 66 66 31 274 3 = (22694647, 1144559421) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 66 + 274 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win16.lo win16.hi 1 (win16.ones 3) = true := by
  change rowCheck 2961 3080 1 ⟨153, 208, 66, 66, 31, 3, 13830⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win16.o4: S=170, D=231, w=74, t=73, u=35, g=4, A=5040
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 845, 879, 912, 944, 975, 1005, 1034, 1062, 1089, 1115, 1140, 1164, 1187, 1209, 1230, 1250, 1269, 1287, 1304, 1320, 1335, 1349, 1362, 1374, 1385, 1395, 1404, 1412, 1419, 1425, 1430, 1434, 1437]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414]
private theorem hMF_o4 : cFastB 74 73 35 305 73 74 = 1439 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1439 = 37 := by decide +kernel
private theorem hML_o4 : buildCMid 74 73 35 305 (nmin (231 + 1) 73) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1439 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 231 74 73 35 = (280642, 37429465, 13429478) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 170 74 73 35 80 152 0 = 960502 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 170 74 73 35 80 72 960502 = 7843918 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 170 74 73 35 72 0 7843918 = 13864349 := by decide +kernel
private theorem hTR_o4 : triRankFastB 170 231 74 73 35 = 13864349 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 80 + 152 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 152 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 231 74 73 35 305 4 37 cML_o4 rIL_o4 1439 40 339 0 0 = (1246301, 9976041) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 231 74 73 35 305 4 37 cML_o4 rIL_o4 1439 40 299 1246301 9976041 = (8512293, 98512323) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 231 74 73 35 305 4 37 cML_o4 rIL_o4 1439 40 259 8512293 98512323 = (18067386, 372426019) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 231 74 73 35 305 4 37 cML_o4 rIL_o4 1439 40 219 18067386 372426019 = (25548637, 850064386) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 231 74 73 35 305 4 37 cML_o4 rIL_o4 1439 40 179 25548637 850064386 = (30730177, 1384977806) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 231 74 73 35 305 4 37 cML_o4 rIL_o4 1439 40 139 30730177 1384977806 = (33610892, 1793550905) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 231 74 73 35 305 4 37 cML_o4 rIL_o4 1439 40 99 33610892 1793550905 = (34448912, 1942574263) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 231 74 73 35 305 4 37 cML_o4 rIL_o4 1439 40 59 34448912 1942574263 = (34468043, 1946625230) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 231 74 73 35 305 4 37 cML_o4 rIL_o4 1439 40 19 34468043 1946625230 = (34468043, 1946625230) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 231 74 73 35 305 4 37 cML_o4 rIL_o4 1439 19 0 34468043 1946625230 = (34468043, 1946625230) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 231 74 73 35 305 4 = (34468043, 1946625230) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 74 + 305 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win16.lo win16.hi 1 (win16.ones 4) = true := by
  change rowCheck 2961 3080 1 ⟨170, 231, 74, 73, 35, 4, 5040⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win16.o5: S=183, D=249, w=80, t=80, u=37, g=5, A=4771
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1006, 1042, 1077, 1111, 1144, 1176, 1207, 1237, 1266, 1294, 1321, 1347, 1372, 1396, 1419, 1441, 1462, 1482, 1501, 1519, 1536, 1552, 1567, 1581, 1594, 1606, 1617, 1627, 1636, 1644, 1651, 1657, 1662, 1666, 1669, 1671]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636]
private theorem hMF_o5 : cFastB 80 80 37 329 80 80 = 1672 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1672 = 40 := by decide +kernel
private theorem hML_o5 : buildCMid 80 80 37 329 (nmin (249 + 1) 80) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1672 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 249 80 80 37 = (351120, 50501506, 18150662) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 183 80 80 37 80 170 0 = 1025168 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 183 80 80 37 80 90 1025168 = 8477343 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 183 80 80 37 80 10 8477343 = 18580502 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 183 80 80 37 10 0 18580502 = 18619277 := by decide +kernel
private theorem hTR_o5 : triRankFastB 183 249 80 80 37 = 18619277 := by
  apply triRankFastB_of_chunk
  rw [show 249 + 1 = 80 + 170 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 170 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 249 80 80 37 329 5 40 cML_o5 rIL_o5 1672 40 369 0 0 = (1347451, 12129955) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 249 80 80 37 329 5 40 cML_o5 rIL_o5 1672 40 329 1347451 12129955 = (9384249, 116621340) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 249 80 80 37 329 5 40 cML_o5 rIL_o5 1672 40 289 9384249 116621340 = (21650359, 441071214) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 249 80 80 37 329 5 40 cML_o5 rIL_o5 1672 40 249 21650359 441071214 = (31634741, 1037274833) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 249 80 80 37 329 5 40 cML_o5 rIL_o5 1672 40 209 31634741 1037274833 = (38957741, 1762652353) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 249 80 80 37 329 5 40 cML_o5 rIL_o5 1672 40 169 38957741 1762652353 = (43605541, 2405069873) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 249 80 80 37 329 5 40 cML_o5 rIL_o5 1672 40 129 43605541 2405069873 = (45647157, 2764075115) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 249 80 80 37 329 5 40 cML_o5 rIL_o5 1672 40 89 45647157 2764075115 = (45931416, 2823758100) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 249 80 80 37 329 5 40 cML_o5 rIL_o5 1672 40 49 45931416 2823758100 = (45931416, 2823758100) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 249 80 80 37 329 5 40 cML_o5 rIL_o5 1672 40 9 45931416 2823758100 = (45931416, 2823758100) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 249 80 80 37 329 5 40 cML_o5 rIL_o5 1672 9 0 45931416 2823758100 = (45931416, 2823758100) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 249 80 80 37 329 5 = (45931416, 2823758100) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 80 + 329 = 40 + 369 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 369 = 40 + 329 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 329 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win16.lo win16.hi 1 (win16.ones 5) = true := by
  change rowCheck 2961 3080 1 ⟨183, 249, 80, 80, 37, 5, 4771⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win16.o6: S=195, D=265, w=85, t=85, u=39, g=6, A=5586
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1100, 1139, 1177, 1214, 1250, 1285, 1319, 1352, 1384, 1415, 1445, 1474, 1502, 1529, 1555, 1580, 1604, 1627, 1649, 1670, 1690, 1709, 1727, 1744, 1760, 1775, 1789, 1802, 1814, 1825, 1835, 1844, 1852, 1859, 1865, 1870, 1874, 1877, 1879]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873]
private theorem hMF_o6 : cFastB 85 85 39 350 85 85 = 1880 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1880 = 43 := by decide +kernel
private theorem hML_o6 : buildCMid 85 85 39 350 (nmin (265 + 1) 85) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1880 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 265 85 85 39 = (420180, 64304460, 23072220) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 195 85 85 39 80 186 0 = 1085335 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 195 85 85 39 80 106 1085335 = 9009075 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 195 85 85 39 80 26 9009075 = 23204720 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 195 85 85 39 26 0 23204720 = 23782115 := by decide +kernel
private theorem hTR_o6 : triRankFastB 195 265 85 85 39 = 23782115 := by
  apply triRankFastB_of_chunk
  rw [show 265 + 1 = 80 + 186 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 186 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 265 85 85 39 350 6 43 cML_o6 rIL_o6 1880 40 395 0 0 = (1436701, 14367491) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 265 85 85 39 350 6 43 cML_o6 rIL_o6 1880 40 355 1436701 14367491 = (10063491, 135006531) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 265 85 85 39 350 6 43 cML_o6 rIL_o6 1880 40 315 10063491 135006531 = (24865228, 508825444) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 265 85 85 39 350 6 43 cML_o6 rIL_o6 1880 40 275 24865228 508825444 = (37342374, 1216936717) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 265 85 85 39 350 6 43 cML_o6 rIL_o6 1880 40 235 37342374 1216936717 = (46846494, 2128071717) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 265 85 85 39 350 6 43 cML_o6 rIL_o6 1880 40 195 46846494 2128071717 = (53342614, 3006928317) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 265 85 85 39 350 6 43 cML_o6 rIL_o6 1880 40 155 53342614 3006928317 = (56841069, 3614890884) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 265 85 85 39 350 6 43 cML_o6 rIL_o6 1880 40 115 56841069 3614890884 = (57808929, 3818271166) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 265 85 85 39 350 6 43 cML_o6 rIL_o6 1880 40 75 57808929 3818271166 = (57828900, 3823172241) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 265 85 85 39 350 6 43 cML_o6 rIL_o6 1880 40 35 57828900 3823172241 = (57828900, 3823172241) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 265 85 85 39 350 6 43 cML_o6 rIL_o6 1880 35 0 57828900 3823172241 = (57828900, 3823172241) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 265 85 85 39 350 6 = (57828900, 3823172241) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 85 + 350 = 40 + 395 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 395 = 40 + 355 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 355 = 40 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 315 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win16.lo win16.hi 1 (win16.ones 6) = true := by
  change rowCheck 2961 3080 1 ⟨195, 265, 85, 85, 39, 6, 5586⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win16.o7: S=199, D=271, w=87, t=86, u=39, g=7, A=116559
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1100, 1140, 1180, 1219, 1257, 1294, 1330, 1365, 1399, 1432, 1464, 1495, 1525, 1554, 1582, 1609, 1635, 1660, 1684, 1707, 1729, 1750, 1770, 1789, 1807, 1824, 1840, 1855, 1869, 1882, 1894, 1905, 1915, 1924, 1932, 1939, 1945, 1950, 1954, 1957]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941]
private theorem hMF_o7 : cFastB 87 86 39 358 86 87 = 1959 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1959 = 44 := by decide +kernel
private theorem hML_o7 : buildCMid 87 86 39 358 (nmin (271 + 1) 86) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1959 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 271 87 86 39 = (447675, 70066285, 25110105) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 199 87 86 39 80 192 0 = 1087544 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 199 87 86 39 80 112 1087544 = 9111611 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 199 87 86 39 80 32 9111611 = 24730163 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 199 87 86 39 32 0 24730163 = 25781851 := by decide +kernel
private theorem hTR_o7 : triRankFastB 199 271 87 86 39 = 25781851 := by
  apply triRankFastB_of_chunk
  rw [show 271 + 1 = 80 + 192 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 192 = 80 + 112 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 112 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 271 87 86 39 358 7 44 cML_o7 rIL_o7 1959 40 405 0 0 = (1466451, 16130637) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 271 87 86 39 358 7 44 cML_o7 rIL_o7 1959 40 365 1466451 16130637 = (10288991, 148294467) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 271 87 86 39 358 7 44 cML_o7 rIL_o7 1959 40 325 10288991 148294467 = (25978031, 552611374) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 271 87 86 39 358 7 44 cML_o7 rIL_o7 1959 40 285 25978031 552611374 = (39361812, 1315012443) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 271 87 86 39 358 7 44 cML_o7 rIL_o7 1959 40 245 39361812 1315012443 = (49652112, 2303305563) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 271 87 86 39 358 7 44 cML_o7 rIL_o7 1959 40 205 49652112 2303305563 = (56808012, 3273166683) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 271 87 86 39 358 7 44 cML_o7 rIL_o7 1959 40 165 56808012 3273166683 = (60833398, 3974606628) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 271 87 86 39 358 7 44 cML_o7 rIL_o7 1959 40 125 60833398 3974606628 = (62100968, 4242208852) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 271 87 86 39 358 7 44 cML_o7 rIL_o7 1959 40 85 62100968 4242208852 = (62153003, 4254999387) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 271 87 86 39 358 7 44 cML_o7 rIL_o7 1959 40 45 62153003 4254999387 = (62153003, 4254999387) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 271 87 86 39 358 7 44 cML_o7 rIL_o7 1959 40 5 62153003 4254999387 = (62153003, 4254999387) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 271 87 86 39 358 7 44 cML_o7 rIL_o7 1959 5 0 62153003 4254999387 = (62153003, 4254999387) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 271 87 86 39 358 7 = (62153003, 4254999387) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 87 + 358 = 40 + 405 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 405 = 40 + 365 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 365 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 325 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win16.lo win16.hi 1 (win16.ones 7) = true := by
  change rowCheck 2961 3080 1 ⟨199, 271, 87, 86, 39, 7, 116559⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win16.o8: S=211, D=287, w=91, t=90, u=43, g=8, A=260703
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1253, 1295, 1336, 1376, 1415, 1453, 1490, 1526, 1561, 1595, 1628, 1660, 1691, 1721, 1750, 1778, 1805, 1831, 1856, 1880, 1903, 1925, 1946, 1966, 1985, 2003, 2020, 2036, 2051, 2065, 2078, 2090, 2101, 2111, 2120, 2128, 2135, 2141, 2146, 2150, 2153]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148]
private theorem hMF_o8 : cFastB 91 90 43 378 90 91 = 2155 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2155 = 46 := by decide +kernel
private theorem hML_o8 : buildCMid 91 90 43 378 (nmin (287 + 1) 90) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2155 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 287 91 90 43 = (522633, 86493827, 30791753) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 211 91 90 43 80 208 0 = 1110846 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 211 91 90 43 80 128 1110846 = 9449978 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 211 91 90 43 80 48 9449978 = 28583614 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 211 91 90 43 48 0 28583614 = 32025019 := by decide +kernel
private theorem hTR_o8 : triRankFastB 211 287 91 90 43 = 32025019 := by
  apply triRankFastB_of_chunk
  rw [show 287 + 1 = 80 + 208 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 208 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 287 91 90 43 378 8 46 cML_o8 rIL_o8 2155 40 429 0 0 = (1555701, 18665673) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 287 91 90 43 378 8 46 cML_o8 rIL_o8 2155 40 389 1555701 18665673 = (10965491, 168933293) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 287 91 90 43 378 8 46 cML_o8 rIL_o8 2155 40 349 10965491 168933293 = (29140264, 627683631) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 287 91 90 43 378 8 46 cML_o8 rIL_o8 2155 40 309 29140264 627683631 = (45265218, 1511694402) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 287 91 90 43 378 8 46 cML_o8 rIL_o8 2155 40 269 45265218 1511694402 = (58014358, 2704863402) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 287 91 90 43 378 8 46 cML_o8 rIL_o8 2155 40 229 58014358 2704863402 = (67315498, 3943830802) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 287 91 90 43 378 8 46 cML_o8 rIL_o8 2155 40 189 67315498 3943830802 = (73168638, 4952756602) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 287 91 90 43 378 8 46 cML_o8 rIL_o8 2155 40 149 73168638 4952756602 = (75704012, 5485633109) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 287 91 90 43 378 8 46 cML_o8 rIL_o8 2155 40 109 75704012 5485633109 = (76070541, 5575517149) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 287 91 90 43 378 8 46 cML_o8 rIL_o8 2155 40 69 76070541 5575517149 = (76070541, 5575517149) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 287 91 90 43 378 8 46 cML_o8 rIL_o8 2155 40 29 76070541 5575517149 = (76070541, 5575517149) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 287 91 90 43 378 8 46 cML_o8 rIL_o8 2155 29 0 76070541 5575517149 = (76070541, 5575517149) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 287 91 90 43 378 8 = (76070541, 5575517149) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 91 + 378 = 40 + 429 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 429 = 40 + 389 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 389 = 40 + 349 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 349 = 40 + 309 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 309 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win16.lo win16.hi 1 (win16.ones 8) = true := by
  change rowCheck 2961 3080 1 ⟨211, 287, 91, 90, 43, 8, 260703⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win16.o9: S=167, D=226, w=76, t=75, u=36, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 887, 922, 956, 989, 1021, 1052, 1082, 1111, 1139, 1166, 1192, 1217, 1241, 1264, 1286, 1307, 1327, 1346, 1364, 1381, 1397, 1412, 1426, 1439, 1451, 1462, 1472, 1481, 1489, 1496, 1502, 1507, 1511, 1514]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479]
private theorem hMF_o9 : cFastB 76 75 36 302 75 76 = 1516 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1516 = 38 := by decide +kernel
private theorem hML_o9 : buildCMid 76 75 36 302 (nmin (226 + 1) 75) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1516 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 226 76 75 36 = (286562, 37630656, 14064730) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 167 76 75 36 80 147 0 = 1126257 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 167 76 75 36 80 67 1126257 = 8597909 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 167 76 75 36 67 0 8597909 = 13865933 := by decide +kernel
private theorem hTR_o9 : triRankFastB 167 226 76 75 36 = 13865933 := by
  apply triRankFastB_of_chunk
  rw [show 226 + 1 = 80 + 147 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 147 = 80 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 226 76 75 36 302 1 38 cML_o9 rIL_o9 1516 40 338 0 0 = (1234401, 6177960) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 226 76 75 36 302 1 38 cML_o9 rIL_o9 1516 40 298 1234401 6177960 = (8485941, 71948407) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 226 76 75 36 302 1 38 cML_o9 rIL_o9 1516 40 258 8485941 71948407 = (18584970, 297556390) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 226 76 75 36 302 1 38 cML_o9 rIL_o9 1516 40 218 18584970 297556390 = (26697949, 735932345) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 226 76 75 36 302 1 38 cML_o9 rIL_o9 1516 40 178 26697949 735932345 = (32402269, 1267081225) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 226 76 75 36 302 1 38 cML_o9 rIL_o9 1516 40 138 32402269 1267081225 = (35682788, 1699331339) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 226 76 75 36 302 1 38 cML_o9 rIL_o9 1516 40 98 35682788 1699331339 = (36764968, 1881246727) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 226 76 75 36 302 1 38 cML_o9 rIL_o9 1516 40 58 36764968 1881246727 = (36813158, 1890953718) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 226 76 75 36 302 1 38 cML_o9 rIL_o9 1516 40 18 36813158 1890953718 = (36813158, 1890953718) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 226 76 75 36 302 1 38 cML_o9 rIL_o9 1516 18 0 36813158 1890953718 = (36813158, 1890953718) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 226 76 75 36 302 1 = (36813158, 1890953718) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 76 + 302 = 40 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 338 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win16.lo win16.hi 1 (win16.ones 9) = true := by
  change rowCheck 2961 3080 1 ⟨167, 226, 76, 75, 36, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win16.h0: S=39, D=53, w=16, t=16, u=7, g=1, A=70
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
private theorem row_h0_ok : rowCheck win16.lo win16.hi 2 (win16.h0) = true := by
  change rowCheck 2961 3080 2 ⟨39, 53, 16, 16, 7, 1, 70⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win16.h1: S=109, D=148, w=48, t=48, u=22, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607]
private theorem hMF_h1 : cFastB 48 48 22 196 48 48 = 621 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_h1 : buildCMid 48 48 22 196 (nmin (148 + 1) 48) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 621 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 148 48 48 22 = (77625, 6643251, 2398877) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 109 48 48 22 80 69 0 = 670324 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 109 48 48 22 69 0 670324 = 2463463 := by decide +kernel
private theorem hTR_h1 : triRankFastB 109 148 48 48 22 = 2463463 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 148 48 48 22 196 12 24 cML_h1 rIL_h1 621 40 204 0 0 = (704851, 11297900) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 148 48 48 22 196 12 24 cML_h1 rIL_h1 621 40 164 704851 11297900 = (2998287, 77905599) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 148 48 48 22 196 12 24 cML_h1 rIL_h1 621 40 124 2998287 77905599 = (4410227, 171289479) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 148 48 48 22 196 12 24 cML_h1 rIL_h1 621 40 84 4410227 171289479 = (4848588, 216101182) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 148 48 48 22 196 12 24 cML_h1 rIL_h1 621 40 44 4848588 216101182 = (4852568, 216640712) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 148 48 48 22 196 12 24 cML_h1 rIL_h1 621 40 4 4852568 216640712 = (4852568, 216640712) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 148 48 48 22 196 12 24 cML_h1 rIL_h1 621 4 0 4852568 216640712 = (4852568, 216640712) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 148 48 48 22 196 12 = (4852568, 216640712) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 48 + 196 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win16.lo win16.hi 2 (win16.h1) = true := by
  change rowCheck 2961 3080 2 ⟨109, 148, 48, 48, 22, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win16_ok : windowCheck win16 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
