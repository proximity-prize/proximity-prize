import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win10.o0: S=111, D=151, w=48, t=48, u=22, g=0, A=60010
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
private theorem row_o0_ok : rowCheck win10.lo win10.hi 1 (win10.ones 0) = true := by
  change rowCheck 2281 2365 1 ⟨111, 151, 48, 48, 22, 0, 60010⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win10.o1: S=122, D=166, w=53, t=52, u=25, g=1, A=41625
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726]
private theorem hMF_o1 : cFastB 53 52 25 219 52 53 = 753 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 753 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 53 52 25 219 (nmin (166 + 1) 52) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 753 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 166 53 52 25 = (105823, 10136357, 3619346) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 122 53 52 25 80 87 0 = 708726 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 122 53 52 25 80 7 708726 = 3745959 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 122 53 52 25 7 0 3745959 = 3755829 := by decide +kernel
private theorem hTR_o1 : triRankFastB 122 166 53 52 25 = 3755829 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 166 53 52 25 219 1 27 cML_o1 rIL_o1 753 40 232 0 0 = (877401, 4402620) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 166 53 52 25 219 1 27 cML_o1 rIL_o1 753 40 192 877401 4402620 = (4472227, 48551577) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 166 53 52 25 219 1 27 cML_o1 rIL_o1 753 40 152 4472227 48551577 = (7441225, 168833048) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 166 53 52 25 219 1 27 cML_o1 rIL_o1 753 40 112 7441225 168833048 = (9212365, 308999328) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 166 53 52 25 219 1 27 cML_o1 rIL_o1 753 40 72 9212365 308999328 = (9820134, 379054285) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 166 53 52 25 219 1 27 cML_o1 rIL_o1 753 40 32 9820134 379054285 = (9840822, 382086431) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 166 53 52 25 219 1 27 cML_o1 rIL_o1 753 32 0 9840822 382086431 = (9840822, 382086431) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 166 53 52 25 219 1 = (9840822, 382086431) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 53 + 219 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win10.lo win10.hi 1 (win10.ones 1) = true := by
  change rowCheck 2281 2365 1 ⟨122, 166, 53, 52, 25, 1, 41625⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win10.o2: S=132, D=180, w=57, t=57, u=26, g=2, A=103887
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861]
private theorem hMF_o2 : cFastB 57 57 26 237 57 57 = 864 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_o2 : buildCMid 57 57 26 237 (nmin (180 + 1) 57) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 864 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 180 57 57 26 = (131760, 13672944, 4842378) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 132 57 57 26 80 101 0 = 733260 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 132 57 57 26 80 21 733260 = 4840824 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 132 57 57 26 21 0 4840824 = 5048031 := by decide +kernel
private theorem hTR_o2 : triRankFastB 132 180 57 57 26 = 5048031 := by
  apply triRankFastB_of_chunk
  rw [show 180 + 1 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 180 57 57 26 237 2 29 cML_o2 rIL_o2 864 40 254 0 0 = (954751, 5742028) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 180 57 57 26 237 2 29 cML_o2 rIL_o2 864 40 214 954751 5742028 = (5279054, 59976877) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 180 57 57 26 237 2 29 cML_o2 rIL_o2 864 40 174 5279054 59976877 = (9160264, 211363652) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 180 57 57 26 237 2 29 cML_o2 rIL_o2 864 40 134 9160264 211363652 = (11675184, 406633572) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 180 57 57 26 237 2 29 cML_o2 rIL_o2 864 40 94 11675184 406633572 = (12816360, 538182567) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 180 57 57 26 237 2 29 cML_o2 rIL_o2 864 40 54 12816360 538182567 = (12957008, 558938461) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 180 57 57 26 237 2 29 cML_o2 rIL_o2 864 40 14 12957008 558938461 = (12957008, 558938461) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 180 57 57 26 237 2 29 cML_o2 rIL_o2 864 14 0 12957008 558938461 = (12957008, 558938461) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 180 57 57 26 237 2 = (12957008, 558938461) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 57 + 237 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win10.lo win10.hi 1 (win10.ones 2) = true := by
  change rowCheck 2281 2365 1 ⟨132, 180, 57, 57, 26, 2, 103887⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win10.o3: S=148, D=201, w=64, t=63, u=30, g=3, A=3318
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
private theorem row_o3_ok : rowCheck win10.lo win10.hi 1 (win10.ones 3) = true := by
  change rowCheck 2281 2365 1 ⟨148, 201, 64, 63, 30, 3, 3318⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win10.o4: S=161, D=219, w=70, t=70, u=32, g=4, A=2297
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 791, 822, 852, 881, 909, 936, 962, 987, 1011, 1034, 1056, 1077, 1097, 1116, 1134, 1151, 1167, 1182, 1196, 1209, 1221, 1232, 1242, 1251, 1259, 1266, 1272, 1277, 1281, 1284, 1286]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266]
private theorem hMF_o4 : cFastB 70 70 32 289 70 70 = 1287 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1287 = 35 := by decide +kernel
private theorem hML_o4 : buildCMid 70 70 32 289 (nmin (219 + 1) 70) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1287 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 219 70 70 32 = (238095, 30098211, 10756097) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 161 70 70 32 80 140 0 = 901770 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 161 70 70 32 80 60 901770 = 7301223 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 161 70 70 32 60 0 7301223 = 11130752 := by decide +kernel
private theorem hTR_o4 : triRankFastB 161 219 70 70 32 = 11130752 := by
  apply triRankFastB_of_chunk
  rw [show 219 + 1 = 80 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 140 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 219 70 70 32 289 4 35 cML_o4 rIL_o4 1287 40 319 0 0 = (1174901, 9406773) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 219 70 70 32 289 4 35 cML_o4 rIL_o4 1287 40 279 1174901 9406773 = (7781914, 92271667) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 219 70 70 32 289 4 35 cML_o4 rIL_o4 1287 40 239 7781914 92271667 = (15646974, 341487768) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 219 70 70 32 289 4 35 cML_o4 rIL_o4 1287 40 199 15646974 341487768 = (21584814, 747173640) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 219 70 70 32 289 4 35 cML_o4 rIL_o4 1287 40 159 21584814 747173640 = (25463754, 1164559960) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 219 70 70 32 289 4 35 cML_o4 rIL_o4 1287 40 119 25463754 1164559960 = (27300593, 1431808357) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 219 70 70 32 289 4 35 cML_o4 rIL_o4 1287 40 79 27300593 1431808357 = (27601838, 1485839979) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 219 70 70 32 289 4 35 cML_o4 rIL_o4 1287 40 39 27601838 1485839979 = (27601838, 1485839979) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 219 70 70 32 289 4 35 cML_o4 rIL_o4 1287 39 0 27601838 1485839979 = (27601838, 1485839979) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 219 70 70 32 289 4 = (27601838, 1485839979) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 70 + 289 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win10.lo win10.hi 1 (win10.ones 4) = true := by
  change rowCheck 2281 2365 1 ⟨161, 219, 70, 70, 32, 4, 2297⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win10.o5: S=169, D=230, w=73, t=73, u=35, g=5, A=2913
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 809, 843, 876, 908, 939, 969, 998, 1026, 1053, 1079, 1104, 1128, 1151, 1173, 1194, 1214, 1233, 1251, 1268, 1284, 1299, 1313, 1326, 1338, 1349, 1359, 1368, 1376, 1383, 1389, 1394, 1398, 1401, 1403]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399]
private theorem hMF_o5 : cFastB 73 73 35 303 73 73 = 1404 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1404 = 37 := by decide +kernel
private theorem hML_o5 : buildCMid 73 73 35 303 (nmin (230 + 1) 73) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1404 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 230 73 73 35 = (273078, 36222966, 12905592) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 169 73 73 35 80 151 0 = 922235 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 169 73 73 35 80 71 922235 = 7631848 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 169 73 73 35 71 0 7631848 = 13403615 := by decide +kernel
private theorem hTR_o5 : triRankFastB 169 230 73 73 35 = 13403615 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 80 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 151 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 230 73 73 35 303 5 37 cML_o5 rIL_o5 1404 40 336 0 0 = (1234401, 11115564) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 230 73 73 35 303 5 37 cML_o5 rIL_o5 1404 40 296 1234401 11115564 = (8385959, 105988696) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 230 73 73 35 303 5 37 cML_o5 rIL_o5 1404 40 256 8385959 105988696 = (17540276, 390363522) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 230 73 73 35 303 5 37 cML_o5 rIL_o5 1404 40 216 17540276 390363522 = (24620717, 866277896) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 230 73 73 35 303 5 37 cML_o5 rIL_o5 1404 40 176 24620717 866277896 = (29455717, 1381814856) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 230 73 73 35 303 5 37 cML_o5 rIL_o5 1404 40 136 29455717 1381814856 = (32047151, 1757845841) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 230 73 73 35 303 5 37 cML_o5 rIL_o5 1404 40 96 32047151 1757845841 = (32708531, 1877344551) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 230 73 73 35 303 5 37 cML_o5 rIL_o5 1404 40 56 32708531 1877344551 = (32714876, 1878713002) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 230 73 73 35 303 5 37 cML_o5 rIL_o5 1404 40 16 32714876 1878713002 = (32714876, 1878713002) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 230 73 73 35 303 5 37 cML_o5 rIL_o5 1404 16 0 32714876 1878713002 = (32714876, 1878713002) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 230 73 73 35 303 5 = (32714876, 1878713002) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 73 + 303 = 40 + 336 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 336 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win10.lo win10.hi 1 (win10.ones 5) = true := by
  change rowCheck 2281 2365 1 ⟨169, 230, 73, 73, 35, 5, 2913⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win10.o6: S=177, D=241, w=77, t=77, u=36, g=6, A=3264
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 924, 959, 993, 1026, 1058, 1089, 1119, 1148, 1176, 1203, 1229, 1254, 1278, 1301, 1323, 1344, 1364, 1383, 1401, 1418, 1434, 1449, 1463, 1476, 1488, 1499, 1509, 1518, 1526, 1533, 1539, 1544, 1548, 1551, 1553]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537]
private theorem hMF_o6 : cFastB 77 77 36 318 77 77 = 1554 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1554 = 39 := by decide +kernel
private theorem hML_o6 : buildCMid 77 77 36 318 (nmin (241 + 1) 77) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1554 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 241 77 77 36 = (316239, 43991668, 15745313) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 177 77 77 36 80 162 0 = 974949 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 177 77 77 36 80 82 974949 = 8094820 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 177 77 77 36 80 2 8094820 = 16222830 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 177 77 77 36 2 0 16222830 = 16223535 := by decide +kernel
private theorem hTR_o6 : triRankFastB 177 241 77 77 36 = 16223535 := by
  apply triRankFastB_of_chunk
  rw [show 241 + 1 = 80 + 162 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 162 = 80 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 82 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 241 77 77 36 318 6 39 cML_o6 rIL_o6 1554 40 355 0 0 = (1293901, 12943355) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 241 77 77 36 318 6 39 cML_o6 rIL_o6 1554 40 315 1293901 12943355 = (8954018, 120593645) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 241 77 77 36 318 6 39 cML_o6 rIL_o6 1554 40 275 8954018 120593645 = (19726743, 442741155) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 241 77 77 36 318 6 39 cML_o6 rIL_o6 1554 40 235 19726743 442741155 = (28261334, 998537159) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 241 77 77 36 318 6 39 cML_o6 rIL_o6 1554 40 195 28261334 998537159 = (34313094, 1631504899) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 241 77 77 36 318 6 39 cML_o6 rIL_o6 1554 40 155 34313094 1631504899 = (37878493, 2143181513) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 241 77 77 36 318 6 39 cML_o6 rIL_o6 1554 40 115 37878493 2143181513 = (39122313, 2367507652) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 241 77 77 36 318 6 39 cML_o6 rIL_o6 1554 40 75 39122313 2367507652 = (39192614, 2382542342) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 241 77 77 36 318 6 39 cML_o6 rIL_o6 1554 40 35 39192614 2382542342 = (39192614, 2382542342) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 241 77 77 36 318 6 39 cML_o6 rIL_o6 1554 35 0 39192614 2382542342 = (39192614, 2382542342) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 241 77 77 36 318 6 = (39192614, 2382542342) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 77 + 318 = 40 + 355 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 355 = 40 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 315 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win10.lo win10.hi 1 (win10.ones 6) = true := by
  change rowCheck 2281 2365 1 ⟨177, 241, 77, 77, 36, 6, 3264⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win10.o7: S=176, D=239, w=78, t=78, u=37, g=7, A=73721
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 930, 966, 1001, 1035, 1068, 1100, 1131, 1161, 1190, 1218, 1245, 1271, 1296, 1320, 1343, 1365, 1386, 1406, 1425, 1443, 1460, 1476, 1491, 1505, 1518, 1530, 1541, 1551, 1560, 1568, 1575, 1581, 1586, 1590, 1593, 1595]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556]
private theorem hMF_o7 : cFastB 78 78 37 317 78 78 = 1596 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1596 = 39 := by decide +kernel
private theorem hML_o7 : buildCMid 78 78 37 317 (nmin (239 + 1) 78) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1596 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 239 78 78 37 = (320796, 44377445, 16182433) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 176 78 78 37 80 160 0 = 1058271 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 176 78 78 37 80 80 1058271 = 8492964 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 176 78 78 37 80 0 8492964 = 16362175 := by decide +kernel
private theorem hTR_o7 : triRankFastB 176 239 78 78 37 = 16362175 := by
  apply triRankFastB_of_chunk
  rw [show 239 + 1 = 80 + 160 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 160 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 239 78 78 37 317 7 39 cML_o7 rIL_o7 1596 40 355 0 0 = (1276051, 14041389) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 239 78 78 37 317 7 39 cML_o7 rIL_o7 1596 40 315 1276051 14041389 = (8836358, 127651083) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 239 78 78 37 317 7 39 cML_o7 rIL_o7 1596 40 275 8836358 127651083 = (19688609, 461052162) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 239 78 78 37 317 7 39 cML_o7 rIL_o7 1596 40 235 19688609 461052162 = (28231845, 1025792283) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 239 78 78 37 317 7 39 cML_o7 rIL_o7 1596 40 195 28231845 1025792283 = (34224725, 1658443683) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 239 78 78 37 317 7 39 cML_o7 rIL_o7 1596 40 155 34224725 1658443683 = (37664261, 2155150579) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 239 78 78 37 317 7 39 cML_o7 rIL_o7 1596 40 115 37664261 2155150579 = (38769531, 2355284142) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 239 78 78 37 317 7 39 cML_o7 rIL_o7 1596 40 75 38769531 2355284142 = (38813415, 2364718478) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 239 78 78 37 317 7 39 cML_o7 rIL_o7 1596 40 35 38813415 2364718478 = (38813415, 2364718478) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 239 78 78 37 317 7 39 cML_o7 rIL_o7 1596 35 0 38813415 2364718478 = (38813415, 2364718478) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 239 78 78 37 317 7 = (38813415, 2364718478) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 78 + 317 = 40 + 355 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 355 = 40 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 315 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win10.lo win10.hi 1 (win10.ones 7) = true := by
  change rowCheck 2281 2365 1 ⟨176, 239, 78, 78, 37, 7, 73721⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win10.o8: S=187, D=255, w=80, t=80, u=38, g=8, A=196925
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 974, 1011, 1047, 1082, 1116, 1149, 1181, 1212, 1242, 1271, 1299, 1326, 1352, 1377, 1401, 1424, 1446, 1467, 1487, 1506, 1524, 1541, 1557, 1572, 1586, 1599, 1611, 1622, 1632, 1641, 1649, 1656, 1662, 1667, 1671, 1674, 1676]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656]
private theorem hMF_o8 : cFastB 80 80 38 335 80 80 = 1677 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1677 = 40 := by decide +kernel
private theorem hML_o8 : buildCMid 80 80 38 335 (nmin (255 + 1) 80) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1677 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 255 80 80 38 = (362232, 53193881, 18766930) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 187 80 80 38 80 176 0 = 952359 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 187 80 80 38 80 96 952359 = 8193013 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 187 80 80 38 80 16 8193013 = 19507424 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 187 80 80 38 16 0 19507424 = 19650836 := by decide +kernel
private theorem hTR_o8 : triRankFastB 187 255 80 80 38 = 19650836 := by
  apply triRankFastB_of_chunk
  rw [show 255 + 1 = 80 + 176 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 176 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 255 80 80 38 335 8 40 cML_o8 rIL_o8 1677 40 375 0 0 = (1365301, 16386025) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 255 80 80 38 335 8 40 cML_o8 rIL_o8 1677 40 335 1365301 16386025 = (9521641, 146853186) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 255 80 80 38 335 8 40 cML_o8 rIL_o8 1677 40 295 9521641 146853186 = (21926952, 529528104) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 255 80 80 38 335 8 40 cML_o8 rIL_o8 1677 40 255 21926952 529528104 = (31921001, 1189955092) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 255 80 80 38 335 8 40 cML_o8 rIL_o8 1677 40 215 31921001 1189955092 = (39236421, 1962757712) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 255 80 80 38 335 8 40 cML_o8 rIL_o8 1677 40 175 39236421 1962757712 = (43868641, 2633894732) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 255 80 80 38 335 8 40 cML_o8 rIL_o8 1677 40 135 43868641 2633894732 = (45876831, 3000675957) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 255 80 80 38 335 8 40 cML_o8 rIL_o8 1677 40 95 45876831 3000675957 = (46136472, 3056981705) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 255 80 80 38 335 8 40 cML_o8 rIL_o8 1677 40 55 46136472 3056981705 = (46136472, 3056981705) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 255 80 80 38 335 8 40 cML_o8 rIL_o8 1677 40 15 46136472 3056981705 = (46136472, 3056981705) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 255 80 80 38 335 8 40 cML_o8 rIL_o8 1677 15 0 46136472 3056981705 = (46136472, 3056981705) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 255 80 80 38 335 8 = (46136472, 3056981705) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 80 + 335 = 40 + 375 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 375 = 40 + 335 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 335 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win10.lo win10.hi 1 (win10.ones 8) = true := by
  change rowCheck 2281 2365 1 ⟨187, 255, 80, 80, 38, 8, 196925⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win10.o9: S=159, D=216, w=69, t=69, u=33, g=1, A=618
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 730, 762, 793, 823, 852, 880, 907, 933, 958, 982, 1005, 1027, 1048, 1068, 1087, 1105, 1122, 1138, 1153, 1167, 1180, 1192, 1203, 1213, 1222, 1230, 1237, 1243, 1248, 1252, 1255, 1257]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257]
private theorem hMF_o9 : cFastB 69 69 33 285 69 69 = 1258 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1258 = 35 := by decide +kernel
private theorem hML_o9 : buildCMid 69 69 33 285 (nmin (216 + 1) 69) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1258 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 216 69 69 33 = (229585, 28623274, 10249878) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 159 69 69 33 80 137 0 = 901546 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 159 69 69 33 80 57 901546 = 7231591 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 159 69 69 33 57 0 7231591 = 10619659 := by decide +kernel
private theorem hTR_o9 : triRankFastB 159 216 69 69 33 = 10619659 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 216 69 69 33 285 1 35 cML_o9 rIL_o9 1258 40 314 0 0 = (1174901, 5882070) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 216 69 69 33 285 1 35 cML_o9 rIL_o9 1258 40 274 1174901 5882070 = (7742633, 68090184) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 216 69 69 33 285 1 35 cML_o9 rIL_o9 1258 40 234 7742633 68090184 = (15566635, 276056369) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 216 69 69 33 285 1 35 cML_o9 rIL_o9 1258 40 194 15566635 276056369 = (21576349, 646804040) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 216 69 69 33 285 1 35 cML_o9 rIL_o9 1258 40 154 21576349 646804040 = (25574749, 1050438100) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 216 69 69 33 285 1 35 cML_o9 rIL_o9 1258 40 114 25574749 1050438100 = (27572113, 1328003759) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 216 69 69 33 285 1 35 cML_o9 rIL_o9 1258 40 74 27572113 1328003759 = (27971773, 1397244423) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 216 69 69 33 285 1 35 cML_o9 rIL_o9 1258 40 34 27971773 1397244423 = (27971919, 1397275259) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 216 69 69 33 285 1 35 cML_o9 rIL_o9 1258 34 0 27971919 1397275259 = (27971919, 1397275259) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 216 69 69 33 285 1 = (27971919, 1397275259) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 69 + 285 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win10.lo win10.hi 1 (win10.ones 9) = true := by
  change rowCheck 2281 2365 1 ⟨159, 216, 69, 69, 33, 1, 618⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win10.h0: S=45, D=61, w=19, t=19, u=9, g=1, A=79
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 74, 82, 89, 95, 100, 104, 107, 109]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem hMF_h0 : cFastB 19 19 9 80 19 19 = 110 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 110 = 10 := by decide +kernel
private theorem hML_h0 : buildCMid 19 19 9 80 (nmin (61 + 1) 19) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 110 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 61 19 19 9 = (5775, 202565, 70180) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 45 19 19 9 62 0 0 = 77271 := by decide +kernel
private theorem hTR_h0 : triRankFastB 45 61 19 19 9 = 77271 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 61 19 19 9 80 1 10 cML_h0 rIL_h0 110 40 59 0 0 = (132433, 1134960) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 61 19 19 9 80 1 10 cML_h0 rIL_h0 110 40 19 132433 1134960 = (188260, 2911374) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 61 19 19 9 80 1 10 cML_h0 rIL_h0 110 19 0 188260 2911374 = (188260, 2911374) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 61 19 19 9 80 1 = (188260, 2911374) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 19 + 80 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win10.lo win10.hi 2 (win10.h0) = true := by
  change rowCheck 2281 2365 2 ⟨45, 61, 19, 19, 9, 1, 79⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win10.h1: S=122, D=166, w=54, t=54, u=25, g=16, A=169
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748]
private theorem hMF_h1 : cFastB 54 54 25 220 54 54 = 780 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem hML_h1 : buildCMid 54 54 25 220 (nmin (166 + 1) 54) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 780 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 166 54 54 25 = (109200, 10486645, 3801590) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 122 54 54 25 80 87 0 = 743099 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 122 54 54 25 80 7 743099 = 3852199 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 122 54 54 25 7 0 3852199 = 3862069 := by decide +kernel
private theorem hTR_h1 : triRankFastB 122 166 54 54 25 = 3862069 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 166 54 54 25 220 16 27 cML_h1 rIL_h1 780 40 234 0 0 = (788151, 15781050) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 166 54 54 25 220 16 27 cML_h1 rIL_h1 780 40 194 788151 15781050 = (3932066, 111573150) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 166 54 54 25 220 16 27 cML_h1 rIL_h1 780 40 154 3932066 111573150 = (6197786, 260955830) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 166 54 54 25 220 16 27 cML_h1 rIL_h1 780 40 114 6197786 260955830 = (7216131, 367028398) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 166 54 54 25 220 16 27 cML_h1 rIL_h1 780 40 74 7216131 367028398 = (7306775, 379452259) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 166 54 54 25 220 16 27 cML_h1 rIL_h1 780 40 34 7306775 379452259 = (7306775, 379452259) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 166 54 54 25 220 16 27 cML_h1 rIL_h1 780 34 0 7306775 379452259 = (7306775, 379452259) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 166 54 54 25 220 16 = (7306775, 379452259) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 54 + 220 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win10.lo win10.hi 2 (win10.h1) = true := by
  change rowCheck 2281 2365 2 ⟨122, 166, 54, 54, 25, 16, 169⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win10_ok : windowCheck win10 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
