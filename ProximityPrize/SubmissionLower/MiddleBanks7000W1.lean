import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win1.o0: S=111, D=151, w=48, t=48, u=22, g=0, A=30992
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
private theorem row_o0_ok : rowCheck win1.lo win1.hi 1 (win1.ones 0) = true := by
  change rowCheck 1201 1275 1 ⟨111, 151, 48, 48, 22, 0, 30992⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win1.o1: S=116, D=158, w=51, t=51, u=24, g=1, A=102362
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 424, 447, 469, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o1 : cFastB 51 51 24 209 51 51 = 700 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 51 51 24 209 (nmin (158 + 1) 51) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 700 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 158 51 51 24 = (93450, 8533000, 3075200) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 116 51 51 24 80 79 0 = 695611 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 116 51 51 24 79 0 695611 = 3143591 := by decide +kernel
private theorem hTR_o1 : triRankFastB 116 158 51 51 24 = 3143591 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 158 51 51 24 209 1 26 cML_o1 rIL_o1 700 40 220 0 0 = (829801, 4165908) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 158 51 51 24 209 1 26 cML_o1 rIL_o1 700 40 180 829801 4165908 = (4026611, 45372836) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 158 51 51 24 209 1 26 cML_o1 rIL_o1 700 40 140 4026611 45372836 = (6529075, 151728672) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 158 51 51 24 209 1 26 cML_o1 rIL_o1 700 40 100 6529075 151728672 = (7915080, 263931192) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 158 51 51 24 209 1 26 cML_o1 rIL_o1 700 40 60 7915080 263931192 = (8271340, 305111383) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 158 51 51 24 209 1 26 cML_o1 rIL_o1 700 40 20 8271340 305111383 = (8272800, 305328416) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 158 51 51 24 209 1 26 cML_o1 rIL_o1 700 20 0 8272800 305328416 = (8272800, 305328416) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 158 51 51 24 209 1 = (8272800, 305328416) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 51 + 209 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win1.lo win1.hi 1 (win1.ones 1) = true := by
  change rowCheck 1201 1275 1 ⟨116, 158, 51, 51, 24, 1, 102362⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win1.o2: S=135, D=184, w=56, t=56, u=22, g=2, A=30992
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 552, 574, 595, 615, 634, 652, 669, 685, 700, 714, 727, 739, 750, 760, 769, 777, 784, 790, 795, 799, 802, 804]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803]
private theorem hMF_o2 : cFastB 56 56 22 240 56 56 = 805 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 805 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 56 56 22 240 (nmin (184 + 1) 56) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 805 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 184 56 56 22 = (126385, 13338045, 4493717) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 135 56 56 22 80 105 0 = 649011 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 135 56 56 22 80 25 649011 = 4650833 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 135 56 56 22 25 0 4650833 = 4992613 := by decide +kernel
private theorem hTR_o2 : triRankFastB 135 184 56 56 22 = 4992613 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 184 56 56 22 240 2 28 cML_o2 rIL_o2 805 40 256 0 0 = (978551, 5884184) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 184 56 56 22 240 2 28 cML_o2 rIL_o2 805 40 216 978551 5884184 = (5198568, 61359899) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 184 56 56 22 240 2 28 cML_o2 rIL_o2 805 40 176 5198568 61359899 = (8903855, 212504127) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 184 56 56 22 240 2 28 cML_o2 rIL_o2 805 40 136 8903855 212504127 = (11332595, 405950207) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 184 56 56 22 240 2 28 cML_o2 rIL_o2 805 40 96 11332595 405950207 = (12477516, 540546788) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 184 56 56 22 240 2 28 cML_o2 rIL_o2 805 40 56 12477516 540546788 = (12637350, 564568189) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 184 56 56 22 240 2 28 cML_o2 rIL_o2 805 40 16 12637350 564568189 = (12637350, 564568189) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 184 56 56 22 240 2 28 cML_o2 rIL_o2 805 16 0 12637350 564568189 = (12637350, 564568189) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 184 56 56 22 240 2 = (12637350, 564568189) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 56 + 240 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win1.lo win1.hi 1 (win1.ones 2) = true := by
  change rowCheck 1201 1275 1 ⟨135, 184, 56, 56, 22, 2, 30992⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win1.o3: S=128, D=174, w=55, t=55, u=25, g=3, A=23634
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794]
private theorem hMF_o3 : cFastB 55 55 25 229 55 55 = 806 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_o3 : buildCMid 55 55 25 229 (nmin (174 + 1) 55) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 806 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 174 55 55 25 = (118885, 11922755, 4214145) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 128 55 55 25 80 95 0 = 720106 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 128 55 55 25 80 15 720106 = 4358037 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 128 55 55 25 15 0 4358037 = 4437937 := by decide +kernel
private theorem hTR_o3 : triRankFastB 128 174 55 55 25 = 4437937 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 174 55 55 25 229 3 28 cML_o3 rIL_o3 806 40 244 0 0 = (913101, 6406356) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 174 55 55 25 229 3 28 cML_o3 rIL_o3 806 40 204 913101 6406356 = (4832390, 62751368) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 174 55 55 25 229 3 28 cML_o3 rIL_o3 806 40 164 4832390 62751368 = (8147108, 206411513) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 174 55 55 25 229 3 28 cML_o3 rIL_o3 806 40 124 8147108 206411513 = (10178508, 373319413) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 174 55 55 25 229 3 28 cML_o3 rIL_o3 806 40 84 10178508 373319413 = (10946963, 464696629) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 174 55 55 25 229 3 28 cML_o3 rIL_o3 806 40 44 10946963 464696629 = (10989555, 471103125) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 174 55 55 25 229 3 28 cML_o3 rIL_o3 806 40 4 10989555 471103125 = (10989555, 471103125) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 174 55 55 25 229 3 28 cML_o3 rIL_o3 806 4 0 10989555 471103125 = (10989555, 471103125) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 174 55 55 25 229 3 = (10989555, 471103125) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 55 + 229 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win1.lo win1.hi 1 (win1.ones 3) = true := by
  change rowCheck 1201 1275 1 ⟨128, 174, 55, 55, 25, 3, 23634⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win1.o4: S=142, D=193, w=61, t=61, u=29, g=4, A=1064
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 584, 612, 639, 665, 690, 714, 737, 759, 780, 800, 819, 837, 854, 870, 885, 899, 912, 924, 935, 945, 954, 962, 969, 975, 980, 984, 987, 989]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962]
private theorem hMF_o4 : cFastB 61 61 29 254 61 61 = 990 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 990 = 31 := by decide +kernel
private theorem hML_o4 : buildCMid 61 61 29 254 (nmin (193 + 1) 61) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 990 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 193 61 61 29 = (161865, 18006450, 6385065) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 142 61 61 29 80 114 0 = 790908 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 142 61 61 29 80 34 790908 = 5864793 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 142 61 61 29 34 0 5864793 = 6699654 := by decide +kernel
private theorem hTR_o4 : triRankFastB 142 193 61 61 29 = 6699654 := by
  apply triRankFastB_of_chunk
  rw [show 193 + 1 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 193 61 61 29 254 4 31 cML_o4 rIL_o4 990 40 275 0 0 = (1020201, 8173359) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 193 61 61 29 254 4 31 cML_o4 rIL_o4 990 40 235 1020201 8173359 = (6054549, 78488451) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 193 61 61 29 254 4 31 cML_o4 rIL_o4 990 40 195 6054549 78488451 = (10926984, 270670952) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 193 61 61 29 254 4 31 cML_o4 rIL_o4 990 40 155 10926984 270670952 = (14239664, 529318372) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 193 61 61 29 254 4 31 cML_o4 rIL_o4 990 40 115 14239664 529318372 = (15969189, 730754240) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 193 61 61 29 254 4 31 cML_o4 rIL_o4 990 40 75 15969189 730754240 = (16341269, 786880248) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 193 61 61 29 254 4 31 cML_o4 rIL_o4 990 40 35 16341269 786880248 = (16341561, 786934887) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 193 61 61 29 254 4 31 cML_o4 rIL_o4 990 35 0 16341561 786934887 = (16341561, 786934887) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 193 61 61 29 254 4 = (16341561, 786934887) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 61 + 254 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win1.lo win1.hi 1 (win1.ones 4) = true := by
  change rowCheck 1201 1275 1 ⟨142, 193, 61, 61, 29, 4, 1064⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win1.o5: S=147, D=200, w=64, t=64, u=29, g=5, A=1027
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 674, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077]
private theorem hMF_o5 : cFastB 64 64 29 264 64 64 = 1080 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem hML_o5 : buildCMid 64 64 29 264 (nmin (200 + 1) 64) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1080 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 200 64 64 29 = (182520, 21073590, 7530065) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 147 64 64 29 80 121 0 = 834480 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 147 64 64 29 80 41 834480 = 6382520 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 147 64 64 29 41 0 6382520 = 7791320 := by decide +kernel
private theorem hTR_o5 : triRankFastB 147 200 64 64 29 = 7791320 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 200 64 64 29 264 5 32 cML_o5 rIL_o5 1080 40 288 0 0 = (1055901, 9513894) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 200 64 64 29 264 5 32 cML_o5 rIL_o5 1080 40 248 1055901 9513894 = (6516867, 88852269) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 200 64 64 29 264 5 32 cML_o5 rIL_o5 1080 40 208 6516867 88852269 = (12105566, 305410389) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 200 64 64 29 264 5 32 cML_o5 rIL_o5 1080 40 168 12105566 305410389 = (16002606, 606223469) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 200 64 64 29 264 5 32 cML_o5 rIL_o5 1080 40 128 16002606 606223469 = (18171685, 857653169) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 200 64 64 29 264 5 32 cML_o5 rIL_o5 1080 40 88 18171685 857653169 = (18767705, 947963537) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 200 64 64 29 264 5 32 cML_o5 rIL_o5 1080 40 48 18767705 947963537 = (18774963, 949307960) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 200 64 64 29 264 5 32 cML_o5 rIL_o5 1080 40 8 18774963 949307960 = (18774963, 949307960) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 200 64 64 29 264 5 32 cML_o5 rIL_o5 1080 8 0 18774963 949307960 = (18774963, 949307960) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 200 64 64 29 264 5 = (18774963, 949307960) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 64 + 264 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win1.lo win1.hi 1 (win1.ones 5) = true := by
  change rowCheck 1201 1275 1 ⟨147, 200, 64, 64, 29, 5, 1027⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win1.o6: S=151, D=205, w=66, t=66, u=30, g=6, A=1120
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 712, 741, 769, 796, 822, 847, 871, 894, 916, 937, 957, 976, 994, 1011, 1027, 1042, 1056, 1069, 1081, 1092, 1102, 1111, 1119, 1126, 1132, 1137, 1141, 1144, 1146]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127]
private theorem hMF_o6 : cFastB 66 66 30 271 66 66 = 1147 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1147 = 33 := by decide +kernel
private theorem hML_o6 : buildCMid 66 66 30 271 (nmin (205 + 1) 66) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1147 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 205 66 66 30 = (198431, 23502030, 8444090) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 151 66 66 30 80 126 0 = 879031 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 151 66 66 30 80 46 879031 = 6779901 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 151 66 66 30 46 0 6779901 = 8715577 := by decide +kernel
private theorem hTR_o6 : triRankFastB 151 205 66 66 30 = 8715577 := by
  apply triRankFastB_of_chunk
  rw [show 205 + 1 = 80 + 126 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 126 = 80 + 46 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 205 66 66 30 271 6 33 cML_o6 rIL_o6 1147 40 297 0 0 = (1079701, 10807151) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 205 66 66 30 271 6 33 cML_o6 rIL_o6 1147 40 257 1079701 10807151 = (6830622, 98510860) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 205 66 66 30 271 6 33 cML_o6 rIL_o6 1147 40 217 6830622 98510860 = (12950612, 335978937) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 205 66 66 30 271 6 33 cML_o6 rIL_o6 1147 40 177 12950612 335978937 = (17278992, 669971737) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 205 66 66 30 271 6 33 cML_o6 rIL_o6 1147 40 137 17278992 669971737 = (19772172, 959337337) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 205 66 66 30 271 6 33 cML_o6 rIL_o6 1147 40 97 19772172 959337337 = (20547857, 1077468111) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 205 66 66 30 271 6 33 cML_o6 rIL_o6 1147 40 57 20547857 1077468111 = (20568513, 1081298330) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 205 66 66 30 271 6 33 cML_o6 rIL_o6 1147 40 17 20568513 1081298330 = (20568513, 1081298330) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 205 66 66 30 271 6 33 cML_o6 rIL_o6 1147 17 0 20568513 1081298330 = (20568513, 1081298330) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 205 66 66 30 271 6 = (20568513, 1081298330) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 66 + 271 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win1.lo win1.hi 1 (win1.ones 6) = true := by
  change rowCheck 1201 1275 1 ⟨151, 205, 66, 66, 30, 6, 1120⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win1.o7: S=158, D=216, w=65, t=65, u=32, g=7, A=3594
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 626, 657, 687, 716, 744, 771, 797, 822, 846, 869, 891, 912, 932, 951, 969, 986, 1002, 1017, 1031, 1044, 1056, 1067, 1077, 1086, 1094, 1101, 1107, 1112, 1116, 1119, 1121]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106]
private theorem hMF_o7 : cFastB 65 65 32 281 65 65 = 1122 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1122 = 33 := by decide +kernel
private theorem hML_o7 : buildCMid 65 65 32 281 (nmin (216 + 1) 65) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1122 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 216 65 65 32 = (207009, 25616008, 8726168) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 158 65 65 32 80 137 0 = 724221 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 158 65 65 32 80 57 724221 = 6291607 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 158 65 65 32 57 0 6291607 = 9535251 := by decide +kernel
private theorem hTR_o7 : triRankFastB 158 216 65 65 32 = 9535251 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 216 65 65 32 281 7 33 cML_o7 rIL_o7 1122 40 306 0 0 = (1139201, 12539742) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 216 65 65 32 281 7 33 cML_o7 rIL_o7 1122 40 266 1139201 12539742 = (7189667, 112184790) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 216 65 65 32 281 7 33 cML_o7 rIL_o7 1122 40 226 7189667 112184790 = (13572316, 376976293) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 216 65 65 32 281 7 33 cML_o7 rIL_o7 1122 40 186 13572316 376976293 = (18187916, 747720193) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 216 65 65 32 281 7 33 cML_o7 rIL_o7 1122 40 146 18187916 747720193 = (21008316, 1084689693) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 216 65 65 32 281 7 33 cML_o7 rIL_o7 1122 40 106 21008316 1084689693 = (22078586, 1252228997) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 216 65 65 32 281 7 33 cML_o7 rIL_o7 1122 40 66 22078586 1252228997 = (22146978, 1265166133) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 216 65 65 32 281 7 33 cML_o7 rIL_o7 1122 40 26 22146978 1265166133 = (22146978, 1265166133) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 216 65 65 32 281 7 33 cML_o7 rIL_o7 1122 26 0 22146978 1265166133 = (22146978, 1265166133) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 216 65 65 32 281 7 = (22146978, 1265166133) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 65 + 281 = 40 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 306 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win1.lo win1.hi 1 (win1.ones 7) = true := by
  change rowCheck 1201 1275 1 ⟨158, 216, 65, 65, 32, 7, 3594⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win1.o8: S=155, D=210, w=71, t=71, u=32, g=8, A=3524
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 824, 855, 885, 914, 942, 969, 995, 1020, 1044, 1067, 1089, 1110, 1130, 1149, 1167, 1184, 1200, 1215, 1229, 1242, 1254, 1265, 1275, 1284, 1292, 1299, 1305, 1310, 1314, 1317, 1319]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298]
private theorem hMF_o8 : cFastB 71 71 32 281 71 71 = 1320 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1320 = 36 := by decide +kernel
private theorem hML_o8 : buildCMid 71 71 32 281 (nmin (210 + 1) 71) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1320 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 210 71 71 32 = (231660, 28288480, 10584728) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 155 71 71 32 80 131 0 = 1050441 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 155 71 71 32 80 51 1050441 = 7784844 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 155 71 71 32 51 0 7784844 = 10382109 := by decide +kernel
private theorem hTR_o8 : triRankFastB 155 210 71 71 32 = 10382109 := by
  apply triRankFastB_of_chunk
  rw [show 210 + 1 = 80 + 131 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 131 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 210 71 71 32 281 8 36 cML_o8 rIL_o8 1320 40 312 0 0 = (1097551, 13180270) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 210 71 71 32 281 8 36 cML_o8 rIL_o8 1320 40 272 1097551 13180270 = (7258104, 115541527) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 210 71 71 32 281 8 36 cML_o8 rIL_o8 1320 40 232 7258104 115541527 = (14489985, 389546583) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 210 71 71 32 281 8 36 cML_o8 rIL_o8 1320 40 192 14489985 389546583 = (19683225, 783104023) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 210 71 71 32 281 8 36 cML_o8 rIL_o8 1320 40 152 19683225 783104023 = (22764465, 1136984663) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 210 71 71 32 281 8 36 cML_o8 rIL_o8 1320 40 112 22764465 1136984663 = (23832561, 1299068028) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 210 71 71 32 281 8 36 cML_o8 rIL_o8 1320 40 72 23832561 1299068028 = (23883706, 1308533529) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 210 71 71 32 281 8 36 cML_o8 rIL_o8 1320 40 32 23883706 1308533529 = (23883706, 1308533529) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 210 71 71 32 281 8 36 cML_o8 rIL_o8 1320 32 0 23883706 1308533529 = (23883706, 1308533529) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 210 71 71 32 281 8 = (23883706, 1308533529) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 71 + 281 = 40 + 312 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 312 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win1.lo win1.hi 1 (win1.ones 8) = true := by
  change rowCheck 1201 1275 1 ⟨155, 210, 71, 71, 32, 8, 3524⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win1.o9: S=133, D=180, w=61, t=60, u=26, g=1, A=738
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 647, 672, 696, 719, 741, 762, 782, 801, 819, 836, 852, 867, 881, 894, 906, 917, 927, 936, 944, 951, 957, 962, 966, 969]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958]
private theorem hMF_o9 : cFastB 61 60 26 241 60 61 = 971 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 971 = 31 := by decide +kernel
private theorem hML_o9 : buildCMid 61 60 26 241 (nmin (180 + 1) 60) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 971 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 180 61 60 26 = (146166, 15300210, 5699220) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 133 61 60 26 80 101 0 = 900466 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 133 61 60 26 80 21 900466 = 5425888 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 133 61 60 26 21 0 5425888 = 5634866 := by decide +kernel
private theorem hTR_o9 : triRankFastB 133 180 61 60 26 = 5634866 := by
  apply triRankFastB_of_chunk
  rw [show 180 + 1 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 180 61 60 26 241 1 31 cML_o9 rIL_o9 971 40 262 0 0 = (960701, 4816866) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 180 61 60 26 241 1 31 cML_o9 rIL_o9 971 40 222 960701 4816866 = (5619774, 54288360) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 180 61 60 26 241 1 31 cML_o9 rIL_o9 971 40 182 5619774 54288360 = (10140595, 204281454) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 180 61 60 26 241 1 31 cML_o9 rIL_o9 971 40 142 10140595 204281454 = (13160095, 418024714) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 180 61 60 26 241 1 31 cML_o9 rIL_o9 971 40 102 13160095 418024714 = (14632165, 578133390) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 180 61 60 26 241 1 31 cML_o9 rIL_o9 971 40 62 14632165 578133390 = (14881787, 613616534) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 180 61 60 26 241 1 31 cML_o9 rIL_o9 971 40 22 14881787 613616534 = (14881787, 613616534) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 180 61 60 26 241 1 31 cML_o9 rIL_o9 971 22 0 14881787 613616534 = (14881787, 613616534) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 180 61 60 26 241 1 = (14881787, 613616534) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 61 + 241 = 40 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 262 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win1.lo win1.hi 1 (win1.ones 9) = true := by
  change rowCheck 1201 1275 1 ⟨133, 180, 61, 60, 26, 1, 738⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win1.h0: S=68, D=92, w=29, t=29, u=14, g=1, A=87
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 149, 162, 174, 185, 195, 204, 212, 219, 225, 230, 234, 237, 239]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237]
private theorem hMF_h0 : cFastB 29 29 14 121 29 29 = 240 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 240 = 15 := by decide +kernel
private theorem hML_h0 : buildCMid 29 29 14 121 (nmin (92 + 1) 29) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 240 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 92 29 29 14 = (18840, 998440, 351520) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 68 29 29 14 80 13 0 = 351734 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 68 29 29 14 13 0 351734 = 378579 := by decide +kernel
private theorem hTR_h0 : triRankFastB 68 92 29 29 14 = 378579 := by
  apply triRankFastB_of_chunk
  rw [show 92 + 1 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 92 29 29 14 121 1 15 cML_h0 rIL_h0 240 40 110 0 0 = (372491, 2189017) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 92 29 29 14 121 1 15 cML_h0 rIL_h0 240 40 70 372491 2189017 = (841658, 14818287) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 92 29 29 14 121 1 15 cML_h0 rIL_h0 240 40 30 841658 14818287 = (948792, 21234657) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 92 29 29 14 121 1 15 cML_h0 rIL_h0 240 30 0 948792 21234657 = (948792, 21234657) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 92 29 29 14 121 1 = (948792, 21234657) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 29 + 121 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win1.lo win1.hi 2 (win1.h0) = true := by
  change rowCheck 1201 1275 2 ⟨68, 92, 29, 29, 14, 1, 87⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win1.h1: S=141, D=191, w=62, t=62, u=29, g=20, A=167
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814, 852, 891, 930, 970, 1010]
private theorem hMF_h1 : cFastB 62 62 29 253 62 62 = 1020 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem hML_h1 : buildCMid 62 62 29 253 (nmin (191 + 1) 62) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 20 1020 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 191 62 62 29 = (164220, 18141125, 6573725) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 141 62 62 29 80 112 0 = 858274 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 141 62 62 29 80 32 858274 = 6044360 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 141 62 62 29 32 0 6044360 = 6748535 := by decide +kernel
private theorem hTR_h1 : triRankFastB 141 191 62 62 29 = 6748535 := by
  apply triRankFastB_of_chunk
  rw [show 191 + 1 = 80 + 112 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 112 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 191 62 62 29 253 20 31 cML_h1 rIL_h1 1020 40 275 0 0 = (913101, 21929073) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 191 62 62 29 253 20 31 cML_h1 rIL_h1 1020 40 235 913101 21929073 = (5357865, 161693947) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 191 62 62 29 253 20 31 cML_h1 rIL_h1 1020 40 195 5357865 161693947 = (9295864, 411784433) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 191 62 62 29 253 20 31 cML_h1 rIL_h1 1020 40 155 9295864 411784433 = (11601864, 648882833) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 191 62 62 29 253 20 31 cML_h1 rIL_h1 1020 40 115 11601864 648882833 = (12319859, 749176598) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 191 62 62 29 253 20 31 cML_h1 rIL_h1 1020 40 75 12319859 749176598 = (12329119, 750797941) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 191 62 62 29 253 20 31 cML_h1 rIL_h1 1020 40 35 12329119 750797941 = (12329119, 750797941) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 191 62 62 29 253 20 31 cML_h1 rIL_h1 1020 35 0 12329119 750797941 = (12329119, 750797941) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 191 62 62 29 253 20 = (12329119, 750797941) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 62 + 253 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win1.lo win1.hi 2 (win1.h1) = true := by
  change rowCheck 1201 1275 2 ⟨141, 191, 62, 62, 29, 20, 167⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win1_ok : windowCheck win1 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
