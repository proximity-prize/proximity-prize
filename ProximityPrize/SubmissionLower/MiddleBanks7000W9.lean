import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win9.o0: S=111, D=151, w=48, t=48, u=22, g=0, A=57656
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
private theorem row_o0_ok : rowCheck win9.lo win9.hi 1 (win9.ones 0) = true := by
  change rowCheck 2111 2280 1 ⟨111, 151, 48, 48, 22, 0, 57656⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win9.o1: S=121, D=164, w=53, t=53, u=25, g=1, A=91021
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751, 753]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753]
private theorem hMF_o1 : cFastB 53 53 25 217 53 53 = 754 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 754 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 53 53 25 217 (nmin (164 + 1) 53) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 754 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 164 53 53 25 = (104429, 9899266, 3572426) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 121 53 53 25 80 85 0 = 737522 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 121 53 53 25 80 5 737522 = 3682751 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 121 53 53 25 5 0 3682751 = 3686881 := by decide +kernel
private theorem hTR_o1 : triRankFastB 121 164 53 53 25 = 3686881 := by
  apply triRankFastB_of_chunk
  rw [show 164 + 1 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 164 53 53 25 217 1 27 cML_o1 rIL_o1 754 40 230 0 0 = (865501, 4343442) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 164 53 53 25 217 1 27 cML_o1 rIL_o1 754 40 190 865501 4343442 = (4407627, 47806126) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 164 53 53 25 217 1 27 cML_o1 rIL_o1 754 40 150 4407627 47806126 = (7320729, 165604618) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 164 53 53 25 217 1 27 cML_o1 rIL_o1 754 40 110 7320729 165604618 = (9034649, 300993638) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 164 53 53 25 217 1 27 cML_o1 rIL_o1 754 40 70 9034649 300993638 = (9593259, 365158958) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 164 53 53 25 217 1 27 cML_o1 rIL_o1 754 40 30 9593259 365158958 = (9607715, 367274602) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 164 53 53 25 217 1 27 cML_o1 rIL_o1 754 30 0 9607715 367274602 = (9607715, 367274602) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 164 53 53 25 217 1 = (9607715, 367274602) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 53 + 217 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win9.lo win9.hi 1 (win9.ones 1) = true := by
  change rowCheck 2111 2280 1 ⟨121, 164, 53, 53, 25, 1, 91021⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win9.o2: S=131, D=178, w=57, t=57, u=26, g=2, A=48393
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861]
private theorem hMF_o2 : cFastB 57 57 26 235 57 57 = 864 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_o2 : buildCMid 57 57 26 235 (nmin (178 + 1) 57) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 864 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 178 57 57 26 = (130032, 13362768, 4777218) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 131 57 57 26 80 99 0 = 761925 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 131 57 57 26 80 19 761925 = 4802260 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 131 57 57 26 19 0 4802260 = 4958535 := by decide +kernel
private theorem hTR_o2 : triRankFastB 131 178 57 57 26 = 4958535 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 178 57 57 26 235 2 29 cML_o2 rIL_o2 864 40 252 0 0 = (942851, 5670950) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 178 57 57 26 235 2 29 cML_o2 rIL_o2 864 40 212 942851 5670950 = (5205974, 59138141) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 178 57 57 26 235 2 29 cML_o2 rIL_o2 864 40 172 5205974 59138141 = (9018064, 207746536) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 178 57 57 26 235 2 29 cML_o2 rIL_o2 864 40 132 9018064 207746536 = (11463864, 397505496) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 178 57 57 26 235 2 29 cML_o2 rIL_o2 864 40 92 11463864 397505496 = (12539145, 521220468) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 178 57 57 26 235 2 29 cML_o2 rIL_o2 864 40 52 12539145 521220468 = (12656230, 538446969) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 178 57 57 26 235 2 29 cML_o2 rIL_o2 864 40 12 12656230 538446969 = (12656230, 538446969) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 178 57 57 26 235 2 29 cML_o2 rIL_o2 864 12 0 12656230 538446969 = (12656230, 538446969) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 178 57 57 26 235 2 = (12656230, 538446969) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 57 + 235 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win9.lo win9.hi 1 (win9.ones 2) = true := by
  change rowCheck 2111 2280 1 ⟨131, 178, 57, 57, 26, 2, 48393⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win9.o3: S=148, D=201, w=64, t=63, u=30, g=3, A=2709
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 650, 679, 707, 734, 760, 785, 809, 832, 854, 875, 895, 914, 932, 949, 965, 980, 994, 1007, 1019, 1030, 1040, 1049, 1057, 1064, 1070, 1075, 1079, 1082]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071]
private theorem hMF_o3 : cFastB 64 63 30 265 63 64 = 1084 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1084 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 64 63 30 265 (nmin (201 + 1) 63) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1084 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 201 64 63 30 = (184312, 21371405, 7619648) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 148 64 63 30 80 122 0 = 837177 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 148 64 63 30 80 42 837177 = 6435844 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 148 64 63 30 42 0 6435844 = 7948272 := by decide +kernel
private theorem hTR_o3 : triRankFastB 148 201 64 63 30 = 7948272 := by
  apply triRankFastB_of_chunk
  rw [show 201 + 1 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 201 64 63 30 265 3 32 cML_o3 rIL_o3 1084 40 289 0 0 = (1073751, 7526559) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 201 64 63 30 265 3 32 cML_o3 rIL_o3 1084 40 249 1073751 7526559 = (6660823, 76057811) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 201 64 63 30 265 3 32 cML_o3 rIL_o3 1084 40 209 6660823 76057811 = (12495726, 278170410) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 201 64 63 30 265 3 32 cML_o3 rIL_o3 1084 40 169 12495726 278170410 = (16654326, 579701250) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 201 64 63 30 265 3 32 cML_o3 rIL_o3 1084 40 129 16654326 579701250 = (19078527, 849645024) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 201 64 63 30 265 3 32 cML_o3 rIL_o3 1084 40 89 19078527 849645024 = (19871417, 966609249) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 201 64 63 30 265 3 32 cML_o3 rIL_o3 1084 40 49 19871417 966609249 = (19898618, 971504822) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 201 64 63 30 265 3 32 cML_o3 rIL_o3 1084 40 9 19898618 971504822 = (19898618, 971504822) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 201 64 63 30 265 3 32 cML_o3 rIL_o3 1084 9 0 19898618 971504822 = (19898618, 971504822) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 201 64 63 30 265 3 = (19898618, 971504822) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 64 + 265 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win9.lo win9.hi 1 (win9.ones 3) = true := by
  change rowCheck 2111 2280 1 ⟨148, 201, 64, 63, 30, 3, 2709⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win9.o4: S=159, D=216, w=69, t=69, u=32, g=4, A=2284
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251, 1253]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230]
private theorem hMF_o4 : cFastB 69 69 32 285 69 69 = 1254 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1254 = 35 := by decide +kernel
private theorem hML_o4 : buildCMid 69 69 32 285 (nmin (216 + 1) 69) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1254 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 216 69 69 32 = (228855, 28531844, 10200608) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 159 69 69 32 80 137 0 = 898406 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 159 69 69 32 80 57 898406 = 7208325 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 159 69 69 32 57 0 7208325 = 10586153 := by decide +kernel
private theorem hTR_o4 : triRankFastB 159 216 69 69 32 = 10586153 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 40 314 0 0 = (1157051, 9264456) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 40 274 1157051 9264456 = (7598203, 90705334) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 40 234 7598203 90705334 = (15096381, 333849457) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 40 194 15096381 333849457 = (20701579, 722721305) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 40 154 20701579 722721305 = (24300499, 1113582685) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 40 114 24300499 1113582685 = (25918785, 1350266839) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 40 74 25918785 1350266839 = (26137524, 1389547898) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 40 34 26137524 1389547898 = (26137524, 1389547898) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 34 0 26137524 1389547898 = (26137524, 1389547898) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 216 69 69 32 285 4 = (26137524, 1389547898) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 69 + 285 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win9.lo win9.hi 1 (win9.ones 4) = true := by
  change rowCheck 2111 2280 1 ⟨159, 216, 69, 69, 32, 4, 2284⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win9.o5: S=167, D=227, w=73, t=73, u=34, g=5, A=2546
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 839, 872, 904, 935, 965, 994, 1022, 1049, 1075, 1100, 1124, 1147, 1169, 1190, 1210, 1229, 1247, 1264, 1280, 1295, 1309, 1322, 1334, 1345, 1355, 1364, 1372, 1379, 1385, 1390, 1394, 1397, 1399]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399]
private theorem hMF_o5 : cFastB 73 73 34 300 73 73 = 1400 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1400 = 37 := by decide +kernel
private theorem hML_o5 : buildCMid 73 73 34 300 (nmin (227 + 1) 73) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1400 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 227 73 73 34 = (268100, 35157500, 12646690) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 167 73 73 34 80 148 0 = 955110 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 167 73 73 34 80 68 955110 = 7745325 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 167 73 73 34 68 0 7745325 = 12995955 := by decide +kernel
private theorem hTR_o5 : triRankFastB 167 227 73 73 34 = 12995955 := by
  apply triRankFastB_of_chunk
  rw [show 227 + 1 = 80 + 148 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 148 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 227 73 73 34 300 5 37 cML_o5 rIL_o5 1400 40 333 0 0 = (1216551, 10955397) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 227 73 73 34 300 5 37 cML_o5 rIL_o5 1400 40 293 1216551 10955397 = (8246621, 104320831) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 227 73 73 34 300 5 37 cML_o5 rIL_o5 1400 40 253 8246621 104320831 = (17203194, 383106580) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 227 73 73 34 300 5 37 cML_o5 rIL_o5 1400 40 213 17203194 383106580 = (24091597, 846424684) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 227 73 73 34 300 5 37 cML_o5 rIL_o5 1400 40 173 24091597 846424684 = (28740917, 1342227644) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 227 73 73 34 300 5 37 cML_o5 rIL_o5 1400 40 133 28740917 1342227644 = (31155797, 1692345916) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 227 73 73 34 300 5 37 cML_o5 rIL_o5 1400 40 93 31155797 1692345916 = (31710587, 1792321949) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 227 73 73 34 300 5 37 cML_o5 rIL_o5 1400 40 53 31710587 1792321949 = (31712697, 1792778578) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 227 73 73 34 300 5 37 cML_o5 rIL_o5 1400 40 13 31712697 1792778578 = (31712697, 1792778578) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 227 73 73 34 300 5 37 cML_o5 rIL_o5 1400 13 0 31712697 1792778578 = (31712697, 1792778578) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 227 73 73 34 300 5 = (31712697, 1792778578) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 73 + 300 = 40 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 333 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win9.lo win9.hi 1 (win9.ones 5) = true := by
  change rowCheck 2111 2280 1 ⟨167, 227, 73, 73, 34, 5, 2546⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win9.o6: S=175, D=238, w=76, t=76, u=36, g=6, A=3054
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 887, 922, 956, 989, 1021, 1052, 1082, 1111, 1139, 1166, 1192, 1217, 1241, 1264, 1286, 1307, 1327, 1346, 1364, 1381, 1397, 1412, 1426, 1439, 1451, 1462, 1472, 1481, 1489, 1496, 1502, 1507, 1511, 1514, 1516]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497]
private theorem hMF_o6 : cFastB 76 76 36 314 76 76 = 1517 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1517 = 38 := by decide +kernel
private theorem hML_o6 : buildCMid 76 76 36 314 (nmin (238 + 1) 76) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1517 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 238 76 76 36 = (304917, 41885887, 14994398) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 175 76 76 36 80 159 0 = 971785 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 175 76 76 36 80 79 971785 = 8023003 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 175 76 76 36 79 0 8023003 = 15492711 := by decide +kernel
private theorem hTR_o6 : triRankFastB 175 238 76 76 36 = 15492711 := by
  apply triRankFastB_of_chunk
  rw [show 238 + 1 = 80 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 159 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 238 76 76 36 314 6 38 cML_o6 rIL_o6 1517 40 350 0 0 = (1276051, 12765338) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 238 76 76 36 314 6 38 cML_o6 rIL_o6 1517 40 310 1276051 12765338 = (8799173, 118780009) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 238 76 76 36 314 6 38 cML_o6 rIL_o6 1517 40 270 8799173 118780009 = (19120629, 434314265) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 238 76 76 36 314 6 38 cML_o6 rIL_o6 1517 40 230 19120629 434314265 = (27234684, 971240687) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 238 76 76 36 314 6 38 cML_o6 rIL_o6 1517 40 190 27234684 971240687 = (32923904, 1572240607) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 238 76 76 36 314 6 38 cML_o6 rIL_o6 1517 40 150 32923904 1572240607 = (36186180, 2043465658) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 238 76 76 36 314 6 38 cML_o6 rIL_o6 1517 40 110 36186180 2043465658 = (37229110, 2232200985) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 238 76 76 36 314 6 38 cML_o6 rIL_o6 1517 40 70 37229110 2232200985 = (37268605, 2240679255) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 238 76 76 36 314 6 38 cML_o6 rIL_o6 1517 40 30 37268605 2240679255 = (37268605, 2240679255) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 238 76 76 36 314 6 38 cML_o6 rIL_o6 1517 30 0 37268605 2240679255 = (37268605, 2240679255) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 238 76 76 36 314 6 = (37268605, 2240679255) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 76 + 314 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win9.lo win9.hi 1 (win9.ones 6) = true := by
  change rowCheck 2111 2280 1 ⟨175, 238, 76, 76, 36, 6, 3054⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win9.o7: S=175, D=238, w=76, t=76, u=34, g=7, A=95389
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 910, 944, 977, 1009, 1040, 1070, 1099, 1127, 1154, 1180, 1205, 1229, 1252, 1274, 1295, 1315, 1334, 1352, 1369, 1385, 1400, 1414, 1427, 1439, 1450, 1460, 1469, 1477, 1484, 1490, 1495, 1499, 1502, 1504]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476]
private theorem hMF_o7 : cFastB 76 76 34 314 76 76 = 1505 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1505 = 38 := by decide +kernel
private theorem hML_o7 : buildCMid 76 76 34 314 (nmin (238 + 1) 76) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1505 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 238 76 76 34 = (302505, 41553050, 14817355) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 175 76 76 34 80 159 0 = 963505 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 175 76 76 34 80 79 963505 = 7959315 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 175 76 76 34 79 0 7959315 = 15371440 := by decide +kernel
private theorem hTR_o7 : triRankFastB 175 238 76 76 34 = 15371440 := by
  apply triRankFastB_of_chunk
  rw [show 238 + 1 = 80 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 159 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 238 76 76 34 314 7 38 cML_o7 rIL_o7 1505 40 350 0 0 = (1270101, 13976100) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 238 76 76 34 314 7 38 cML_o7 rIL_o7 1505 40 310 1270101 13976100 = (8738156, 126965724) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 238 76 76 34 314 7 38 cML_o7 rIL_o7 1505 40 270 8738156 126965724 = (18869241, 454834922) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 238 76 76 34 314 7 38 cML_o7 rIL_o7 1505 40 230 18869241 454834922 = (26779859, 996865926) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 238 76 76 34 314 7 38 cML_o7 rIL_o7 1505 40 190 26779859 996865926 = (32283679, 1591374086) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 238 76 76 34 314 7 38 cML_o7 rIL_o7 1505 40 150 32283679 1591374086 = (35379909, 2045929294) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 238 76 76 34 314 7 38 cML_o7 rIL_o7 1505 40 110 35379909 2045929294 = (36304209, 2215293036) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 238 76 76 34 314 7 38 cML_o7 rIL_o7 1505 40 70 36304209 2215293036 = (36328745, 2220627311) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 238 76 76 34 314 7 38 cML_o7 rIL_o7 1505 40 30 36328745 2220627311 = (36328745, 2220627311) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 238 76 76 34 314 7 38 cML_o7 rIL_o7 1505 30 0 36328745 2220627311 = (36328745, 2220627311) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 238 76 76 34 314 7 = (36328745, 2220627311) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 76 + 314 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win9.lo win9.hi 1 (win9.ones 7) = true := by
  change rowCheck 2111 2280 1 ⟨175, 238, 76, 76, 34, 7, 95389⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win9.o8: S=184, D=250, w=79, t=78, u=38, g=8, A=285156
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 935, 972, 1008, 1043, 1077, 1110, 1142, 1173, 1203, 1232, 1260, 1287, 1313, 1338, 1362, 1385, 1407, 1428, 1448, 1467, 1485, 1502, 1518, 1533, 1547, 1560, 1572, 1583, 1593, 1602, 1610, 1617, 1623, 1628, 1632, 1635]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614]
private theorem hMF_o8 : cFastB 79 78 38 329 78 79 = 1637 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1637 = 40 := by decide +kernel
private theorem hML_o8 : buildCMid 79 78 38 329 (nmin (250 + 1) 78) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1637 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 250 79 78 38 = (346265, 49894397, 17715227) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 184 79 78 38 80 171 0 = 985380 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 184 79 78 38 80 91 985380 = 8271719 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 184 79 78 38 80 11 8271719 = 18503683 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 184 79 78 38 11 0 18503683 = 18554162 := by decide +kernel
private theorem hTR_o8 : triRankFastB 184 250 79 78 38 = 18554162 := by
  apply triRankFastB_of_chunk
  rw [show 250 + 1 = 80 + 171 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 171 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 250 79 78 38 329 8 40 cML_o8 rIL_o8 1637 40 368 0 0 = (1335551, 16029830) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 250 79 78 38 329 8 40 cML_o8 rIL_o8 1637 40 328 1335551 16029830 = (9295984, 143403088) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 250 79 78 38 329 8 40 cML_o8 rIL_o8 1637 40 288 9295984 143403088 = (21064640, 514490605) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 250 79 78 38 329 8 40 cML_o8 rIL_o8 1637 40 248 21064640 514490605 = (30454460, 1145023762) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 250 79 78 38 329 8 40 cML_o8 rIL_o8 1637 40 208 30454460 1145023762 = (37228040, 1867804922) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 250 79 78 38 329 8 40 cML_o8 rIL_o8 1637 40 168 37228040 1867804922 = (41382420, 2473680482) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 250 79 78 38 329 8 40 cML_o8 rIL_o8 1637 40 128 41382420 2473680482 = (43016456, 2773104065) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 250 79 78 38 329 8 40 cML_o8 rIL_o8 1637 40 88 43016456 2773104065 = (43164597, 2805255162) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 250 79 78 38 329 8 40 cML_o8 rIL_o8 1637 40 48 43164597 2805255162 = (43164597, 2805255162) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 250 79 78 38 329 8 40 cML_o8 rIL_o8 1637 40 8 43164597 2805255162 = (43164597, 2805255162) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 250 79 78 38 329 8 40 cML_o8 rIL_o8 1637 8 0 43164597 2805255162 = (43164597, 2805255162) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 250 79 78 38 329 8 = (43164597, 2805255162) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 79 + 329 = 40 + 368 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 368 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win9.lo win9.hi 1 (win9.ones 8) = true := by
  change rowCheck 2111 2280 1 ⟨184, 250, 79, 78, 38, 8, 285156⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win9.o9: S=157, D=213, w=69, t=69, u=32, g=1, A=597
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251, 1253]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222]
private theorem hMF_o9 : cFastB 69 69 32 282 69 69 = 1254 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1254 = 35 := by decide +kernel
private theorem hML_o9 : buildCMid 69 69 32 282 (nmin (213 + 1) 69) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1254 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 213 69 69 32 = (225093, 27723014, 10028579) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 157 69 69 32 80 134 0 = 933093 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 157 69 69 32 80 54 933093 = 7305804 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 157 69 69 32 54 0 7305804 = 10275011 := by decide +kernel
private theorem hTR_o9 : triRankFastB 157 213 69 69 32 = 10275011 := by
  apply triRankFastB_of_chunk
  rw [show 213 + 1 = 80 + 134 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 134 = 80 + 54 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 40 311 0 0 = (1157051, 5793303) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 40 271 1157051 5793303 = (7604572, 66964107) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 40 231 7604572 66964107 = (15249720, 270675281) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 40 191 15249720 270675281 = (21086129, 630989564) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 40 151 21086129 630989564 = (24917609, 1017773824) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 40 111 24917609 1017773824 = (26760630, 1273573450) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 40 71 26760630 1273573450 = (27083320, 1329279708) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 40 31 27083320 1329279708 = (27083320, 1329279708) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 31 0 27083320 1329279708 = (27083320, 1329279708) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 213 69 69 32 282 1 = (27083320, 1329279708) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 69 + 282 = 40 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 311 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win9.lo win9.hi 1 (win9.ones 9) = true := by
  change rowCheck 2111 2280 1 ⟨157, 213, 69, 69, 32, 1, 597⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win9.h0: S=48, D=65, w=20, t=20, u=9, g=1, A=80
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118]
private theorem hMF_h0 : cFastB 20 20 9 85 20 20 = 120 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_h0 : buildCMid 20 20 9 85 (nmin (65 + 1) 20) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 120 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 65 20 20 9 = (6720, 250790, 85780) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 48 20 20 9 66 0 0 = 96121 := by decide +kernel
private theorem hTR_h0 : triRankFastB 48 65 20 20 9 = 96121 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 65 20 20 9 85 1 10 cML_h0 rIL_h0 120 40 65 0 0 = (154280, 1274818) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 65 20 20 9 85 1 10 cML_h0 rIL_h0 120 40 25 154280 1274818 = (233916, 3841159) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 65 20 20 9 85 1 10 cML_h0 rIL_h0 120 25 0 233916 3841159 = (233971, 3844564) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 65 20 20 9 85 1 = (233971, 3844564) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 20 + 85 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win9.lo win9.hi 2 (win9.h0) = true := by
  change rowCheck 2111 2280 2 ⟨48, 65, 20, 20, 9, 1, 80⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win9.h1: S=144, D=195, w=63, t=63, u=30, g=20, A=188
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814, 852, 891, 930, 970, 1010, 1051]
private theorem hMF_h1 : cFastB 63 63 30 258 63 63 = 1054 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem hML_h1 : buildCMid 63 63 30 258 (nmin (195 + 1) 63) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 20 1054 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 195 63 63 30 = (173383, 19542741, 7060622) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 144 63 63 30 80 116 0 = 866251 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 144 63 63 30 80 36 866251 = 6295813 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 144 63 63 30 36 0 6295813 = 7284865 := by decide +kernel
private theorem hTR_h1 : triRankFastB 144 195 63 63 30 = 7284865 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 80 + 116 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 116 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 195 63 63 30 258 20 32 cML_h1 rIL_h1 1054 40 281 0 0 = (936901, 22499629) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 195 63 63 30 258 20 32 cML_h1 rIL_h1 1054 40 241 936901 22499629 = (5599394, 167414982) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 195 63 63 30 258 20 32 cML_h1 rIL_h1 1054 40 201 5599394 167414982 = (9857782, 433859967) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 195 63 63 30 258 20 32 cML_h1 rIL_h1 1054 40 161 9857782 433859967 = (12429782, 696107067) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 195 63 63 30 258 20 32 cML_h1 rIL_h1 1054 40 121 12429782 696107067 = (13339781, 822964504) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 195 63 63 30 258 20 32 cML_h1 rIL_h1 1054 40 81 13339781 822964504 = (13366725, 827649142) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 195 63 63 30 258 20 32 cML_h1 rIL_h1 1054 40 41 13366725 827649142 = (13366725, 827649142) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 195 63 63 30 258 20 32 cML_h1 rIL_h1 1054 40 1 13366725 827649142 = (13366725, 827649142) := by decide +kernel
private theorem hPK_h1_8 : pluckerChunk 195 63 63 30 258 20 32 cML_h1 rIL_h1 1054 1 0 13366725 827649142 = (13366725, 827649142) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 195 63 63 30 258 20 = (13366725, 827649142) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 63 + 258 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_7]
  exact hPK_h1_8
private theorem row_h1_ok : rowCheck win9.lo win9.hi 2 (win9.h1) = true := by
  change rowCheck 2111 2280 2 ⟨144, 195, 63, 63, 30, 20, 188⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win9_ok : windowCheck win9 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
