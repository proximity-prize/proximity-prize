import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win6.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=23787
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591, 593]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576]
private theorem hMF_o0 : cFastB 47 47 21 194 47 47 = 594 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 594 = 24 := by decide +kernel
private theorem hML_o0 : buildCMid 47 47 21 194 (nmin (147 + 1) 47) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 594 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 147 47 47 21 = (73953, 6274521, 2233968) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 108 47 47 21 80 68 0 = 635134 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 108 47 47 21 68 0 635134 = 2323843 := by decide +kernel
private theorem hTR_o0 : triRankFastB 108 147 47 47 21 = 2323843 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 201 0 0 = (770301, 3099717) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 161 770301 3099717 = (3353636, 36429657) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 121 3353636 36429657 = (5217920, 118765777) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 81 5217920 118765777 = (6133624, 193988405) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 41 6133624 193988405 = (6273670, 210007311) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 1 6273670 210007311 = (6273670, 210007311) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 1 0 6273670 210007311 = (6273670, 210007311) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 147 47 47 21 194 0 = (6273670, 210007311) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 47 + 194 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  exact hPK_o0_6
private theorem row_o0_ok : rowCheck win6.lo win6.hi 1 (win6.ones 0) = true := by
  change rowCheck 1841 2190 1 ⟨108, 147, 47, 47, 21, 0, 23787⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win6.o1: S=118, D=160, w=51, t=51, u=23, g=1, A=32273
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673]
private theorem hMF_o1 : cFastB 51 51 23 211 51 51 = 696 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 696 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 51 51 23 211 (nmin (160 + 1) 51) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 696 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 160 51 51 23 = (94308, 8706032, 3095676) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 118 51 51 23 80 81 0 = 691589 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 118 51 51 23 80 1 691589 = 3253763 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 118 51 51 23 1 0 3253763 = 3253881 := by decide +kernel
private theorem hTR_o1 : triRankFastB 118 160 51 51 23 = 3253881 := by
  apply triRankFastB_of_chunk
  rw [show 160 + 1 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 160 51 51 23 211 1 26 cML_o1 rIL_o1 696 40 222 0 0 = (841701, 4225086) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 160 51 51 23 211 1 26 cML_o1 rIL_o1 696 40 182 841701 4225086 = (4074899, 46092708) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 160 51 51 23 211 1 26 cML_o1 rIL_o1 696 40 142 4074899 46092708 = (6615982, 154449654) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 160 51 51 23 211 1 26 cML_o1 rIL_o1 696 40 102 6615982 154449654 = (8046982, 270618854) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 160 51 51 23 211 1 26 cML_o1 rIL_o1 696 40 62 8046982 270618854 = (8439722, 316241001) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 160 51 51 23 211 1 26 cML_o1 rIL_o1 696 40 22 8439722 316241001 = (8442654, 316676750) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 160 51 51 23 211 1 26 cML_o1 rIL_o1 696 22 0 8442654 316676750 = (8442654, 316676750) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 160 51 51 23 211 1 = (8442654, 316676750) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 51 + 211 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win6.lo win6.hi 1 (win6.ones 1) = true := by
  change rowCheck 1841 2190 1 ⟨118, 160, 51, 51, 23, 1, 32273⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win6.o2: S=126, D=171, w=55, t=55, u=27, g=2, A=56724
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 461, 487, 512, 536, 559, 581, 602, 622, 641, 659, 676, 692, 707, 721, 734, 746, 757, 767, 776, 784, 791, 797, 802, 806, 809, 811]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803]
private theorem hMF_o2 : cFastB 55 55 27 226 55 55 = 812 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 812 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 55 55 27 226 (nmin (171 + 1) 55) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 812 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 171 55 55 27 = (117334, 11590488, 4172868) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 126 55 55 27 80 92 0 = 753851 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 126 55 55 27 80 12 753851 = 4265380 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 126 55 55 27 12 0 4265380 = 4308241 := by decide +kernel
private theorem hTR_o2 : triRankFastB 126 171 55 55 27 = 4308241 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 171 55 55 27 226 2 28 cML_o2 rIL_o2 812 40 241 0 0 = (901201, 5422177) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 171 55 55 27 226 2 28 cML_o2 rIL_o2 812 40 201 901201 5422177 = (4794467, 56052761) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 171 55 55 27 226 2 28 cML_o2 rIL_o2 812 40 161 4794467 56052761 = (8117381, 191714894) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 171 55 55 27 226 2 28 cML_o2 rIL_o2 812 40 121 8117381 191714894 = (10150341, 353313334) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 171 55 55 27 226 2 28 cML_o2 rIL_o2 812 40 81 10150341 353313334 = (10914416, 442046979) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 171 55 55 27 226 2 28 cML_o2 rIL_o2 812 40 41 10914416 442046979 = (10956315, 448228038) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 171 55 55 27 226 2 28 cML_o2 rIL_o2 812 40 1 10956315 448228038 = (10956315, 448228038) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 171 55 55 27 226 2 28 cML_o2 rIL_o2 812 1 0 10956315 448228038 = (10956315, 448228038) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 171 55 55 27 226 2 = (10956315, 448228038) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 55 + 226 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win6.lo win6.hi 1 (win6.ones 2) = true := by
  change rowCheck 1841 2190 1 ⟨126, 171, 55, 55, 27, 2, 56724⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win6.o3: S=159, D=218, w=75, t=74, u=35, g=3, A=1354
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 881, 915, 948, 980, 1011, 1041, 1070, 1098, 1125, 1151, 1176, 1200, 1223, 1245, 1266, 1286, 1305, 1323, 1340, 1356, 1371, 1385, 1398, 1410, 1421, 1431, 1440, 1448, 1455, 1461, 1466, 1470, 1473]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464]
private theorem hMF_o3 : cFastB 75 74 35 293 74 75 = 1475 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1475 = 38 := by decide +kernel
private theorem hML_o3 : buildCMid 75 74 35 293 (nmin (218 + 1) 74) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1475 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 218 75 74 35 = (267750, 34019400, 12947190) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 159 75 74 35 80 139 0 = 1078346 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 159 75 74 35 80 59 1078346 = 8279570 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 159 75 74 35 59 0 8279570 = 12071480 := by decide +kernel
private theorem hTR_o3 : triRankFastB 159 218 75 74 35 = 12071480 := by
  apply triRankFastB_of_chunk
  rw [show 218 + 1 = 80 + 139 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 139 = 80 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 218 75 74 35 293 3 38 cML_o3 rIL_o3 1475 40 328 0 0 = (1174901, 8231872) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 218 75 74 35 293 3 38 cML_o3 rIL_o3 1475 40 288 1174901 8231872 = (8008321, 84342708) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 218 75 74 35 293 3 38 cML_o3 rIL_o3 1475 40 248 8008321 84342708 = (17148760, 324780447) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 218 75 74 35 293 3 38 cML_o3 rIL_o3 1475 40 208 17148760 324780447 = (24227649, 751029467) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 218 75 74 35 293 3 38 cML_o3 rIL_o3 1475 40 168 24227649 751029467 = (28952589, 1220619607) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 218 75 74 35 293 3 38 cML_o3 rIL_o3 1475 40 128 28952589 1220619607 = (31333088, 1547895258) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 218 75 74 35 293 3 38 cML_o3 rIL_o3 1475 40 88 31333088 1547895258 = (31842468, 1635709685) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 218 75 74 35 293 3 38 cML_o3 rIL_o3 1475 40 48 31842468 1635709685 = (31843389, 1635902762) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 218 75 74 35 293 3 38 cML_o3 rIL_o3 1475 40 8 31843389 1635902762 = (31843389, 1635902762) := by decide +kernel
private theorem hPK_o3_9 : pluckerChunk 218 75 74 35 293 3 38 cML_o3 rIL_o3 1475 8 0 31843389 1635902762 = (31843389, 1635902762) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 218 75 74 35 293 3 = (31843389, 1635902762) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 75 + 293 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_8]
  exact hPK_o3_9
private theorem row_o3_ok : rowCheck win6.lo win6.hi 1 (win6.ones 3) = true := by
  change rowCheck 1841 2190 1 ⟨159, 218, 75, 74, 35, 3, 1354⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win6.o4: S=175, D=239, w=78, t=77, u=34, g=4, A=841
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 910, 945, 980, 1014, 1047, 1079, 1110, 1140, 1169, 1197, 1224, 1250, 1275, 1299, 1322, 1344, 1365, 1385, 1404, 1422, 1439, 1455, 1470, 1484, 1497, 1509, 1520, 1530, 1539, 1547, 1554, 1560, 1565, 1569, 1572]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570]
private theorem hMF_o4 : cFastB 78 77 34 317 77 78 = 1574 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1574 = 39 := by decide +kernel
private theorem hML_o4 : buildCMid 78 77 34 317 (nmin (239 + 1) 77) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1574 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 239 78 77 34 = (316413, 43765098, 15854124) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 175 78 77 34 80 160 0 = 1003573 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 175 78 77 34 80 80 1003573 = 8224060 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 175 78 77 34 80 0 8224060 = 15927717 := by decide +kernel
private theorem hTR_o4 : triRankFastB 175 239 78 77 34 = 15927717 := by
  apply triRankFastB_of_chunk
  rw [show 239 + 1 = 80 + 160 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 160 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 239 78 77 34 317 4 39 cML_o4 rIL_o4 1574 40 355 0 0 = (1293901, 10355553) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 239 78 77 34 317 4 39 cML_o4 rIL_o4 1574 40 315 1293901 10355553 = (8949327, 102634801) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 239 78 77 34 317 4 39 cML_o4 rIL_o4 1574 40 275 8949327 102634801 = (19934008, 392357585) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 239 78 77 34 317 4 39 cML_o4 rIL_o4 1574 40 235 19934008 392357585 = (28755700, 920142598) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 239 78 77 34 317 4 39 cML_o4 rIL_o4 1574 40 195 28755700 920142598 = (35069340, 1546170698) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 239 78 77 34 317 4 39 cML_o4 rIL_o4 1574 40 155 35069340 1546170698 = (38864619, 2070299477) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 239 78 77 34 317 4 39 cML_o4 rIL_o4 1574 40 115 38864619 2070299477 = (40285779, 2319179755) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 239 78 77 34 317 4 39 cML_o4 rIL_o4 1574 40 75 40285779 2319179755 = (40394719, 2341903262) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 239 78 77 34 317 4 39 cML_o4 rIL_o4 1574 40 35 40394719 2341903262 = (40394719, 2341903262) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 239 78 77 34 317 4 39 cML_o4 rIL_o4 1574 35 0 40394719 2341903262 = (40394719, 2341903262) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 239 78 77 34 317 4 = (40394719, 2341903262) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 78 + 317 = 40 + 355 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 355 = 40 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 315 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win6.lo win6.hi 1 (win6.ones 4) = true := by
  change rowCheck 1841 2190 1 ⟨175, 239, 78, 77, 34, 4, 841⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win6.o5: S=186, D=250, w=83, t=83, u=38, g=5, A=906
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1091, 1128, 1164, 1199, 1233, 1266, 1298, 1329, 1359, 1388, 1416, 1443, 1469, 1494, 1518, 1541, 1563, 1584, 1604, 1623, 1641, 1658, 1674, 1689, 1703, 1716, 1728, 1739, 1749, 1758, 1766, 1773, 1779, 1784, 1788, 1791, 1793]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761]
private theorem hMF_o5 : cFastB 83 83 38 333 83 83 = 1794 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1794 = 42 := by decide +kernel
private theorem hML_o5 : buildCMid 83 83 38 333 (nmin (250 + 1) 83) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1794 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 250 83 83 38 = (375843, 54507401, 20125209) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 186 83 83 38 80 171 0 = 1247149 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 186 83 83 38 80 91 1247149 = 9526910 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 186 83 83 38 80 11 9526910 = 20426136 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 186 83 83 38 11 0 20426136 = 20477187 := by decide +kernel
private theorem hTR_o5 : triRankFastB 186 250 83 83 38 = 20477187 := by
  apply triRankFastB_of_chunk
  rw [show 250 + 1 = 80 + 171 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 171 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 250 83 83 38 333 5 42 cML_o5 rIL_o5 1794 40 376 0 0 = (1353401, 12183344) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 250 83 83 38 333 5 42 cML_o5 rIL_o5 1794 40 336 1353401 12183344 = (9431456, 117177079) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 250 83 83 38 333 5 42 cML_o5 rIL_o5 1794 40 296 9431456 117177079 = (22641249, 445354663) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 250 83 83 38 333 5 42 cML_o5 rIL_o5 1794 40 256 22641249 445354663 = (33547595, 1062344020) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 250 83 83 38 333 5 42 cML_o5 rIL_o5 1794 40 216 33547595 1062344020 = (41612595, 1833955800) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 250 83 83 38 333 5 42 cML_o5 rIL_o5 1794 40 176 41612595 1833955800 = (46807195, 2534602780) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 250 83 83 38 333 5 42 cML_o5 rIL_o5 1794 40 136 46807195 2534602780 = (49193719, 2946721306) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 250 83 83 38 333 5 42 cML_o5 rIL_o5 1794 40 96 49193719 2946721306 = (49591099, 3029135368) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 250 83 83 38 333 5 42 cML_o5 rIL_o5 1794 40 56 49591099 3029135368 = (49591099, 3029135368) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 250 83 83 38 333 5 42 cML_o5 rIL_o5 1794 40 16 49591099 3029135368 = (49591099, 3029135368) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 250 83 83 38 333 5 42 cML_o5 rIL_o5 1794 16 0 49591099 3029135368 = (49591099, 3029135368) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 250 83 83 38 333 5 = (49591099, 3029135368) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 83 + 333 = 40 + 376 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 376 = 40 + 336 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 336 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win6.lo win6.hi 1 (win6.ones 5) = true := by
  change rowCheck 1841 2190 1 ⟨186, 250, 83, 83, 38, 5, 906⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win6.o6: S=188, D=258, w=81, t=80, u=36, g=6, A=1217
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 962, 999, 1036, 1072, 1107, 1141, 1174, 1206, 1237, 1267, 1296, 1324, 1351, 1377, 1402, 1426, 1449, 1471, 1492, 1512, 1531, 1549, 1566, 1582, 1597, 1611, 1624, 1636, 1647, 1657, 1666, 1674, 1681, 1687, 1692, 1696, 1699]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659]
private theorem hMF_o6 : cFastB 81 80 36 339 80 81 = 1701 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1701 = 41 := by decide +kernel
private theorem hML_o6 : buildCMid 81 80 36 339 (nmin (258 + 1) 80) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1701 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 258 81 80 36 = (371709, 55226961, 19403700) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 188 81 80 36 80 179 0 = 908850 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 188 81 80 36 80 99 908850 = 8030502 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 188 81 80 36 80 19 8030502 = 19867228 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 188 81 80 36 19 0 19867228 = 20099313 := by decide +kernel
private theorem hTR_o6 : triRankFastB 188 258 81 80 36 = 20099313 := by
  apply triRankFastB_of_chunk
  rw [show 258 + 1 = 80 + 179 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 179 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 258 81 80 36 339 6 41 cML_o6 rIL_o6 1701 40 380 0 0 = (1395051, 13952118) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 258 81 80 36 339 6 41 cML_o6 rIL_o6 1701 40 340 1395051 13952118 = (9740305, 130803943) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 258 81 80 36 339 6 41 cML_o6 rIL_o6 1701 40 300 9740305 130803943 = (22721398, 488073100) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 258 81 80 36 339 6 41 cML_o6 rIL_o6 1701 40 260 22721398 488073100 = (33369165, 1138811889) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 258 81 80 36 339 6 41 cML_o6 rIL_o6 1701 40 220 33369165 1138811889 = (41307865, 1936980409) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 258 81 80 36 339 6 41 cML_o6 rIL_o6 1701 40 180 41307865 1936980409 = (46524965, 2666646529) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 258 81 80 36 339 6 41 cML_o6 rIL_o6 1701 40 140 46524965 2666646529 = (49050026, 3115970165) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 258 81 80 36 339 6 41 cML_o6 rIL_o6 1701 40 100 49050026 3115970165 = (49535036, 3219312770) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 258 81 80 36 339 6 41 cML_o6 rIL_o6 1701 40 60 49535036 3219312770 = (49535203, 3219355004) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 258 81 80 36 339 6 41 cML_o6 rIL_o6 1701 40 20 49535203 3219355004 = (49535203, 3219355004) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 258 81 80 36 339 6 41 cML_o6 rIL_o6 1701 20 0 49535203 3219355004 = (49535203, 3219355004) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 258 81 80 36 339 6 = (49535203, 3219355004) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 81 + 339 = 40 + 380 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 380 = 40 + 340 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 340 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win6.lo win6.hi 1 (win6.ones 6) = true := by
  change rowCheck 1841 2190 1 ⟨188, 258, 81, 80, 36, 6, 1217⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win6.o7: S=167, D=227, w=72, t=72, u=33, g=7, A=102258
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 832, 864, 895, 925, 954, 982, 1009, 1035, 1060, 1084, 1107, 1129, 1150, 1170, 1189, 1207, 1224, 1240, 1255, 1269, 1282, 1294, 1305, 1315, 1324, 1332, 1339, 1345, 1350, 1354, 1357, 1359]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322]
private theorem hMF_o7 : cFastB 72 72 33 299 72 72 = 1360 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1360 = 36 := by decide +kernel
private theorem hML_o7 : buildCMid 72 72 33 299 (nmin (227 + 1) 72) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1360 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 227 72 72 33 = (261120, 34181220, 12140040) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 167 72 72 33 80 148 0 = 912296 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 167 72 72 33 80 68 912296 = 7504365 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 167 72 72 33 68 0 7504365 = 12688950 := by decide +kernel
private theorem hTR_o7 : triRankFastB 167 227 72 72 33 = 12688950 := by
  apply triRankFastB_of_chunk
  rw [show 227 + 1 = 80 + 148 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 148 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 227 72 72 33 299 7 36 cML_o7 rIL_o7 1360 40 331 0 0 = (1204651, 13257921) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 227 72 72 33 299 7 36 cML_o7 rIL_o7 1360 40 291 1204651 13257921 = (8104671, 119744430) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 227 72 72 33 299 7 36 cML_o7 rIL_o7 1360 40 251 8104671 119744430 = (16596433, 420167870) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 227 72 72 33 299 7 36 cML_o7 rIL_o7 1360 40 211 16596433 420167870 = (23017158, 887484162) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 227 72 72 33 299 7 36 cML_o7 rIL_o7 1360 40 171 23017158 887484162 = (27261918, 1363625642) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 227 72 72 33 299 7 36 cML_o7 rIL_o7 1360 40 131 27261918 1363625642 = (29339677, 1676061399) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 227 72 72 33 299 7 36 cML_o7 rIL_o7 1360 40 91 29339677 1676061399 = (29717187, 1745871073) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 227 72 72 33 299 7 36 cML_o7 rIL_o7 1360 40 51 29717187 1745871073 = (29717187, 1745871073) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 227 72 72 33 299 7 36 cML_o7 rIL_o7 1360 40 11 29717187 1745871073 = (29717187, 1745871073) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 227 72 72 33 299 7 36 cML_o7 rIL_o7 1360 11 0 29717187 1745871073 = (29717187, 1745871073) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 227 72 72 33 299 7 = (29717187, 1745871073) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 72 + 299 = 40 + 331 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 331 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win6.lo win6.hi 1 (win6.ones 7) = true := by
  change rowCheck 1841 2190 1 ⟨167, 227, 72, 72, 33, 7, 102258⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win6.o8: S=176, D=240, w=75, t=75, u=34, g=8, A=928484
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 909, 942, 974, 1005, 1035, 1064, 1092, 1119, 1145, 1170, 1194, 1217, 1239, 1260, 1280, 1299, 1317, 1334, 1350, 1365, 1379, 1392, 1404, 1415, 1425, 1434, 1442, 1449, 1455, 1460, 1464, 1467, 1469]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452]
private theorem hMF_o8 : cFastB 75 75 34 315 75 75 = 1470 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1470 = 38 := by decide +kernel
private theorem hML_o8 : buildCMid 75 75 34 315 (nmin (240 + 1) 75) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1470 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 240 75 75 34 = (299145, 41323415, 14484505) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 176 75 75 34 80 161 0 = 889651 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 176 75 75 34 80 81 889651 = 7609620 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 176 75 75 34 80 1 7609620 = 15289949 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 176 75 75 34 1 0 15289949 = 15290125 := by decide +kernel
private theorem hTR_o8 : triRankFastB 176 240 75 75 34 = 15290125 := by
  apply triRankFastB_of_chunk
  rw [show 240 + 1 = 80 + 161 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 161 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 240 75 75 34 315 8 38 cML_o8 rIL_o8 1470 40 350 0 0 = (1276051, 15317440) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 240 75 75 34 315 8 38 cML_o8 rIL_o8 1470 40 310 1276051 15317440 = (8757106, 136426531) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 240 75 75 34 315 8 38 cML_o8 rIL_o8 1470 40 270 8757106 136426531 = (18661183, 479708300) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 240 75 75 34 315 8 38 cML_o8 rIL_o8 1470 40 230 18661183 479708300 = (26353324, 1030764646) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 240 75 75 34 315 8 38 cML_o8 rIL_o8 1470 40 190 26353324 1030764646 = (31693764, 1624469666) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 240 75 75 34 315 8 38 cML_o8 rIL_o8 1470 40 150 31693764 1624469666 = (34682460, 2072741922) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 240 75 75 34 315 8 38 cML_o8 rIL_o8 1470 40 110 34682460 2072741922 = (35549150, 2234260728) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 240 75 75 34 315 8 38 cML_o8 rIL_o8 1470 40 70 35549150 2234260728 = (35568204, 2238466772) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 240 75 75 34 315 8 38 cML_o8 rIL_o8 1470 40 30 35568204 2238466772 = (35568204, 2238466772) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 240 75 75 34 315 8 38 cML_o8 rIL_o8 1470 30 0 35568204 2238466772 = (35568204, 2238466772) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 240 75 75 34 315 8 = (35568204, 2238466772) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 75 + 315 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win6.lo win6.hi 1 (win6.ones 8) = true := by
  change rowCheck 1841 2190 1 ⟨176, 240, 75, 75, 34, 8, 928484⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win6.o9: S=136, D=185, w=60, t=60, u=27, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927]
private theorem hMF_o9 : cFastB 60 60 27 245 60 60 = 952 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_o9 : buildCMid 60 60 27 245 (nmin (185 + 1) 60) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 952 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 185 60 60 27 = (148512, 15888166, 5736500) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 136 60 60 27 80 106 0 = 809347 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 136 60 60 27 80 26 809347 = 5471806 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 136 60 60 27 26 0 5471806 = 5855917 := by decide +kernel
private theorem hTR_o9 : triRankFastB 136 185 60 60 27 = 5855917 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 185 60 60 27 245 1 30 cML_o9 rIL_o9 952 40 265 0 0 = (990451, 4964811) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 185 60 60 27 245 1 30 cML_o9 rIL_o9 952 40 225 990451 4964811 = (5770171, 56129431) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 185 60 60 27 245 1 30 cML_o9 rIL_o9 952 40 185 5770171 56129431 = (10384727, 212320363) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 185 60 60 27 245 1 30 cML_o9 rIL_o9 952 40 145 10384727 212320363 = (13520007, 437320483) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 185 60 60 27 245 1 30 cML_o9 rIL_o9 952 40 105 13520007 437320483 = (15134363, 614899621) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 185 60 60 27 245 1 30 cML_o9 rIL_o9 952 40 65 15134363 614899621 = (15468333, 662999034) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 185 60 60 27 245 1 30 cML_o9 rIL_o9 952 40 25 15468333 662999034 = (15468438, 663018015) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 185 60 60 27 245 1 30 cML_o9 rIL_o9 952 25 0 15468438 663018015 = (15468438, 663018015) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 185 60 60 27 245 1 = (15468438, 663018015) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 60 + 245 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win6.lo win6.hi 1 (win6.ones 9) = true := by
  change rowCheck 1841 2190 1 ⟨136, 185, 60, 60, 27, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win6.h0: S=53, D=72, w=22, t=22, u=10, g=1, A=80
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 98, 107, 115, 122, 128, 133, 137, 140, 142]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141]
private theorem hMF_h0 : cFastB 22 22 10 94 22 22 = 143 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 143 = 11 := by decide +kernel
private theorem hML_h0 : buildCMid 22 22 10 94 (nmin (72 + 1) 22) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 143 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 72 22 22 10 = (8866, 366223, 124784) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 53 22 22 10 73 0 0 = 139355 := by decide +kernel
private theorem hTR_h0 : triRankFastB 53 72 22 22 10 = 139355 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 72 22 22 10 94 1 11 cML_h0 rIL_h0 143 40 76 0 0 = (200585, 1525421) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 72 22 22 10 94 1 11 cML_h0 rIL_h0 143 40 36 200585 1525421 = (340528, 6013770) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 72 22 22 10 94 1 11 cML_h0 rIL_h0 143 36 0 340528 6013770 = (343696, 6205818) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 72 22 22 10 94 1 = (343696, 6205818) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 22 + 94 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win6.lo win6.hi 2 (win6.h0) = true := by
  change rowCheck 1841 2190 2 ⟨53, 72, 22, 22, 10, 1, 80⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win6.h1: S=138, D=188, w=61, t=61, u=29, g=18, A=170
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 584, 612, 639, 665, 690, 714, 737, 759, 780, 800, 819, 837, 854, 870, 885, 899, 912, 924, 935, 945, 954, 962, 969, 975, 980, 984, 987, 989]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856, 893, 931, 969]
private theorem hMF_h1 : cFastB 61 61 29 249 61 61 = 990 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 990 = 31 := by decide +kernel
private theorem hML_h1 : buildCMid 61 61 29 249 (nmin (188 + 1) 61) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 18 990 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 188 61 61 29 = (156915, 17061000, 6184790) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 138 61 61 29 80 109 0 = 821700 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 138 61 61 29 80 29 821700 = 5738045 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 138 61 61 29 29 0 5738045 = 6263960 := by decide +kernel
private theorem hTR_h1 : triRankFastB 138 188 61 61 29 = 6263960 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 188 61 61 29 249 18 31 cML_h1 rIL_h1 990 40 270 0 0 = (907151, 19972132) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 188 61 61 29 249 18 31 cML_h1 rIL_h1 990 40 230 907151 19972132 = (5249261, 148800323) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 188 61 61 29 249 18 31 cML_h1 rIL_h1 990 40 190 5249261 148800323 = (9031496, 383142570) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 188 61 61 29 249 18 31 cML_h1 rIL_h1 990 40 150 9031496 383142570 = (11229736, 605639590) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 188 61 61 29 249 18 31 cML_h1 rIL_h1 990 40 110 11229736 605639590 = (11893886, 697189606) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 188 61 61 29 249 18 31 cML_h1 rIL_h1 990 40 70 11893886 697189606 = (11901181, 698452488) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 188 61 61 29 249 18 31 cML_h1 rIL_h1 990 40 30 11901181 698452488 = (11901181, 698452488) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 188 61 61 29 249 18 31 cML_h1 rIL_h1 990 30 0 11901181 698452488 = (11901181, 698452488) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 188 61 61 29 249 18 = (11901181, 698452488) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 61 + 249 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win6.lo win6.hi 2 (win6.h1) = true := by
  change rowCheck 1841 2190 2 ⟨138, 188, 61, 61, 29, 18, 170⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win6_ok : windowCheck win6 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
