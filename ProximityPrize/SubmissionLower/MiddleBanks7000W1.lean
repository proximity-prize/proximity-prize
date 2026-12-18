import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win1.o0: S=106, D=144, w=46, t=46, u=21, g=0, A=21685
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 362, 382, 401, 419, 436, 452, 467, 481, 494, 506, 517, 527, 536, 544, 551, 557, 562, 566, 569, 571]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552]
private theorem hMF_o0 : cFastB 46 46 21 190 46 46 = 572 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 572 = 23 := by decide +kernel
private theorem hML_o0 : buildCMid 46 46 21 190 (nmin (144 + 1) 46) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 572 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 144 46 46 21 = (69784, 5799365, 2066504) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 106 46 46 21 80 65 0 = 629327 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 106 46 46 21 65 0 629327 = 2158447 := by decide +kernel
private theorem hTR_o0 : triRankFastB 106 144 46 46 21 = 2158447 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 196 0 0 = (752451, 3028800) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 156 752451 3028800 = (3187690, 35340502) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 116 3187690 35340502 = (4900789, 112700228) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 76 4900789 112700228 = (5700985, 179031578) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 36 5700985 179031578 = (5799005, 190250111) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 36 0 5799005 190250111 = (5799005, 190250111) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 144 46 46 21 190 0 = (5799005, 190250111) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 46 + 190 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win1.lo win1.hi 1 (win1.ones 0) = true := by
  change rowCheck 976 1100 1 ⟨106, 144, 46, 46, 21, 0, 21685⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win1.o1: S=111, D=151, w=48, t=48, u=22, g=1, A=11175
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597]
private theorem hMF_o1 : cFastB 48 48 22 199 48 48 = 621 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 48 48 22 199 (nmin (151 + 1) 48) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 621 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 151 48 48 22 = (79488, 6922701, 2458010) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 111 48 48 22 80 72 0 = 645484 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 111 48 48 22 72 0 645484 = 2570950 := by decide +kernel
private theorem hTR_o1 : triRankFastB 111 151 48 48 22 = 2570950 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 151 48 48 22 199 1 24 cML_o1 rIL_o1 621 40 207 0 0 = (788151, 3958785) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 151 48 48 22 199 1 24 cML_o1 rIL_o1 621 40 167 788151 3958785 = (3527404, 42373658) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 151 48 48 22 199 1 24 cML_o1 rIL_o1 621 40 127 3527404 42373658 = (5525229, 133773674) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 151 48 48 22 199 1 24 cML_o1 rIL_o1 621 40 87 5525229 133773674 = (6530744, 218120122) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 151 48 48 22 199 1 24 cML_o1 rIL_o1 621 40 47 6530744 218120122 = (6702047, 238085579) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 151 48 48 22 199 1 24 cML_o1 rIL_o1 621 40 7 6702047 238085579 = (6702047, 238085579) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 151 48 48 22 199 1 24 cML_o1 rIL_o1 621 7 0 6702047 238085579 = (6702047, 238085579) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 151 48 48 22 199 1 = (6702047, 238085579) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 48 + 199 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win1.lo win1.hi 1 (win1.ones 1) = true := by
  change rowCheck 976 1100 1 ⟨111, 151, 48, 48, 22, 1, 11175⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win1.o2: S=128, D=178, w=59, t=59, u=29, g=2, A=5780
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 524, 552, 579, 605, 630, 654, 677, 699, 720, 740, 759, 777, 794, 810, 825, 839, 852, 864, 875, 885, 894, 902, 909, 915, 920, 924, 927, 929]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921]
private theorem hMF_o2 : cFastB 59 59 29 237 59 59 = 930 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 930 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 59 59 29 237 (nmin (178 + 1) 59) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 930 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 178 59 59 29 = (139035, 14352845, 5301465) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 128 59 59 29 80 99 0 = 750871 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 128 59 59 29 80 19 750871 = 4837006 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 128 59 59 29 19 0 4837006 = 4989291 := by decide +kernel
private theorem hTR_o2 : triRankFastB 128 178 59 59 29 = 4989291 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 178 59 59 29 237 2 30 cML_o2 rIL_o2 930 40 256 0 0 = (942851, 5670950) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 178 59 59 29 237 2 30 cML_o2 rIL_o2 930 40 216 942851 5670950 = (5401946, 59304512) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 178 59 59 29 237 2 30 cML_o2 rIL_o2 930 40 176 5401946 59304512 = (9549851, 212132359) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 178 59 59 29 237 2 30 cML_o2 rIL_o2 930 40 136 9549851 212132359 = (12236491, 414000619) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 178 59 59 29 237 2 30 cML_o2 rIL_o2 930 40 96 12236491 414000619 = (13447012, 550435922) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 178 59 59 29 237 2 30 cML_o2 rIL_o2 930 40 56 13447012 550435922 = (13596284, 572092204) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 178 59 59 29 237 2 30 cML_o2 rIL_o2 930 40 16 13596284 572092204 = (13596284, 572092204) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 178 59 59 29 237 2 30 cML_o2 rIL_o2 930 16 0 13596284 572092204 = (13596284, 572092204) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 178 59 59 29 237 2 = (13596284, 572092204) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 59 + 237 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win1.lo win1.hi 1 (win1.ones 2) = true := by
  change rowCheck 976 1100 1 ⟨128, 178, 59, 59, 29, 2, 5780⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win1.o3: S=162, D=218, w=73, t=71, u=30, g=3, A=308
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 806, 837, 868, 899, 929, 958, 986, 1013, 1039, 1064, 1088, 1111, 1133, 1154, 1174, 1193, 1211, 1228, 1244, 1259, 1273, 1286, 1298, 1309, 1319, 1328, 1336, 1343, 1349, 1354, 1358]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351]
private theorem hMF_o3 : cFastB 73 71 30 291 71 73 = 1361 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1361 = 36 := by decide +kernel
private theorem hML_o3 : buildCMid 73 71 30 291 (nmin (218 + 1) 71) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1361 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 218 73 71 30 = (248490, 31447937, 11553657) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 162 73 71 30 80 139 0 = 1074155 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 162 73 71 30 80 59 1074155 = 8031403 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 162 73 71 30 59 0 8031403 = 11773473 := by decide +kernel
private theorem hTR_o3 : triRankFastB 162 218 73 71 30 = 11773473 := by
  apply triRankFastB_of_chunk
  rw [show 218 + 1 = 80 + 139 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 139 = 80 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 218 73 71 30 291 3 36 cML_o3 rIL_o3 1361 40 324 0 0 = (1174901, 8231872) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 218 73 71 30 291 3 36 cML_o3 rIL_o3 1361 40 284 1174901 8231872 = (7861054, 84270530) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 218 73 71 30 291 3 36 cML_o3 rIL_o3 1361 40 244 7861054 84270530 = (16242522, 321220392) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 218 73 71 30 291 3 36 cML_o3 rIL_o3 1361 40 204 16242522 321220392 = (22669459, 727529159) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 218 73 71 30 291 3 36 cML_o3 rIL_o3 1361 40 164 22669459 727529159 = (26921119, 1163243659) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 218 73 71 30 291 3 36 cML_o3 rIL_o3 1361 40 124 26921119 1163243659 = (29010738, 1456936887) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 218 73 71 30 291 3 36 cML_o3 rIL_o3 1361 40 84 29010738 1456936887 = (29411638, 1527157203) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 218 73 71 30 291 3 36 cML_o3 rIL_o3 1361 40 44 29411638 1527157203 = (29411705, 1527171568) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 218 73 71 30 291 3 36 cML_o3 rIL_o3 1361 40 4 29411705 1527171568 = (29411705, 1527171568) := by decide +kernel
private theorem hPK_o3_9 : pluckerChunk 218 73 71 30 291 3 36 cML_o3 rIL_o3 1361 4 0 29411705 1527171568 = (29411705, 1527171568) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 218 73 71 30 291 3 = (29411705, 1527171568) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 73 + 291 = 40 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 324 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_8]
  exact hPK_o3_9
private theorem row_o3_ok : rowCheck win1.lo win1.hi 1 (win1.ones 3) = true := by
  change rowCheck 976 1100 1 ⟨162, 218, 73, 71, 30, 3, 308⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win1.o4: S=173, D=238, w=81, t=81, u=33, g=4, A=362
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 867, 901, 935, 969, 1003, 1037, 1071, 1105, 1138, 1170, 1201, 1231, 1260, 1288, 1315, 1341, 1366, 1390, 1413, 1435, 1456, 1476, 1495, 1513, 1530, 1546, 1561, 1575, 1588, 1600, 1611, 1621, 1630, 1638, 1645, 1651, 1656, 1660, 1663, 1665]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651]
private theorem hMF_o4 : cFastB 81 81 33 319 81 81 = 1666 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1666 = 40 := by decide +kernel
private theorem hML_o4 : buildCMid 81 81 33 319 (nmin (238 + 1) 81) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1666 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 238 81 81 33 = (330701, 45803338, 17057222) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 173 81 81 33 80 159 0 = 1079518 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 173 81 81 33 80 79 1079518 = 8633585 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 173 81 81 33 79 0 8633585 = 16176775 := by decide +kernel
private theorem hTR_o4 : triRankFastB 173 238 81 81 33 = 16176775 := by
  apply triRankFastB_of_chunk
  rw [show 238 + 1 = 80 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 159 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 238 81 81 33 319 4 40 cML_o4 rIL_o4 1666 40 360 0 0 = (1287951, 10308114) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 238 81 81 33 319 4 40 cML_o4 rIL_o4 1666 40 320 1287951 10308114 = (8895202, 102121867) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 238 81 81 33 319 4 40 cML_o4 rIL_o4 1666 40 280 8895202 102121867 = (20447056, 391242567) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 238 81 81 33 319 4 40 cML_o4 rIL_o4 1666 40 240 20447056 391242567 = (29805467, 925267014) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 238 81 81 33 319 4 40 cML_o4 rIL_o4 1666 40 200 29805467 925267014 = (36520827, 1571134994) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 238 81 81 33 319 4 40 cML_o4 rIL_o4 1666 40 160 36520827 1571134994 = (40570668, 2118498972) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 238 81 81 33 319 4 40 cML_o4 rIL_o4 1666 40 120 40570668 2118498972 = (42111178, 2384050572) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 238 81 81 33 319 4 40 cML_o4 rIL_o4 1666 40 80 42111178 2384050572 = (42240153, 2410645411) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 238 81 81 33 319 4 40 cML_o4 rIL_o4 1666 40 40 42240153 2410645411 = (42240153, 2410645411) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 238 81 81 33 319 4 40 cML_o4 rIL_o4 1666 40 0 42240153 2410645411 = (42240153, 2410645411) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 238 81 81 33 319 4 = (42240153, 2410645411) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 81 + 319 = 40 + 360 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 360 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win1.lo win1.hi 1 (win1.ones 4) = true := by
  change rowCheck 976 1100 1 ⟨173, 238, 81, 81, 33, 4, 362⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win1.o5: S=174, D=240, w=82, t=81, u=35, g=5, A=399
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1026, 1062, 1098, 1133, 1167, 1200, 1232, 1263, 1293, 1322, 1350, 1377, 1403, 1428, 1452, 1475, 1497, 1518, 1538, 1557, 1575, 1592, 1608, 1623, 1637, 1650, 1662, 1673, 1683, 1692, 1700, 1707, 1713, 1718, 1722, 1725]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719]
private theorem hMF_o5 : cFastB 82 81 35 322 81 82 = 1727 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1727 = 41 := by decide +kernel
private theorem hML_o5 : buildCMid 82 81 35 322 (nmin (240 + 1) 81) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1727 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 240 82 81 35 = (345441, 48272145, 18132450) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 174 82 81 35 80 161 0 = 1095863 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 174 82 81 35 80 81 1095863 = 8815053 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 174 82 81 35 80 1 8815053 = 16919148 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 174 82 81 35 1 0 16919148 = 16919322 := by decide +kernel
private theorem hTR_o5 : triRankFastB 174 240 82 81 35 = 16919322 := by
  apply triRankFastB_of_chunk
  rw [show 240 + 1 = 80 + 161 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 161 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 240 82 81 35 322 5 41 cML_o5 rIL_o5 1727 40 364 0 0 = (1293901, 11649454) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 240 82 81 35 322 5 41 cML_o5 rIL_o5 1727 40 324 1293901 11649454 = (8966921, 111623252) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 240 82 81 35 322 5 41 cML_o5 rIL_o5 1727 40 284 8966921 111623252 = (20989210, 420526799) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 240 82 81 35 322 5 41 cML_o5 rIL_o5 1727 40 244 20989210 420526799 = (30732332, 985414395) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 240 82 81 35 322 5 41 cML_o5 rIL_o5 1727 40 204 30732332 985414395 = (37734032, 1665467515) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 240 82 81 35 322 5 41 cML_o5 rIL_o5 1727 40 164 37734032 1665467515 = (41972571, 2242429236) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 240 82 81 35 322 5 41 cML_o5 rIL_o5 1727 40 124 41972571 2242429236 = (43602851, 2525085210) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 240 82 81 35 322 5 41 cML_o5 rIL_o5 1727 40 84 43602851 2525085210 = (43746827, 2554926469) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 240 82 81 35 322 5 41 cML_o5 rIL_o5 1727 40 44 43746827 2554926469 = (43746827, 2554926469) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 240 82 81 35 322 5 41 cML_o5 rIL_o5 1727 40 4 43746827 2554926469 = (43746827, 2554926469) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 240 82 81 35 322 5 41 cML_o5 rIL_o5 1727 4 0 43746827 2554926469 = (43746827, 2554926469) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 240 82 81 35 322 5 = (43746827, 2554926469) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 82 + 322 = 40 + 364 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 364 = 40 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 324 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win1.lo win1.hi 1 (win1.ones 5) = true := by
  change rowCheck 976 1100 1 ⟨174, 240, 82, 81, 35, 5, 399⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win1.o6: S=197, D=266, w=84, t=82, u=35, g=6, A=285
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1026, 1062, 1098, 1134, 1170, 1205, 1239, 1272, 1304, 1335, 1365, 1394, 1422, 1449, 1475, 1500, 1524, 1547, 1569, 1590, 1610, 1629, 1647, 1664, 1680, 1695, 1709, 1722, 1734, 1745, 1755, 1764, 1772, 1779, 1785, 1790, 1794]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786]
private theorem hMF_o6 : cFastB 84 82 35 350 82 84 = 1797 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1797 = 42 := by decide +kernel
private theorem hML_o6 : buildCMid 84 82 35 350 (nmin (266 + 1) 82) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1797 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 266 84 82 35 = (404449, 61989209, 21734050) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 197 84 82 35 80 187 0 = 1055000 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 197 84 82 35 80 107 1055000 = 8739178 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 197 84 82 35 80 27 8739178 = 22758877 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 197 84 82 35 27 0 22758877 = 23407462 := by decide +kernel
private theorem hTR_o6 : triRankFastB 197 266 84 82 35 = 23407462 := by
  apply triRankFastB_of_chunk
  rw [show 266 + 1 = 80 + 187 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 187 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 266 84 82 35 350 6 42 cML_o6 rIL_o6 1797 40 394 0 0 = (1442651, 14426830) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 266 84 82 35 350 6 42 cML_o6 rIL_o6 1797 40 354 1442651 14426830 = (10092601, 135598025) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 266 84 82 35 350 6 42 cML_o6 rIL_o6 1797 40 314 10092601 135598025 = (24321174, 509120401) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 266 84 82 35 350 6 42 cML_o6 rIL_o6 1797 40 274 24321174 509120401 = (36238655, 1205827262) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 266 84 82 35 350 6 42 cML_o6 rIL_o6 1797 40 234 36238655 1205827262 = (45306035, 2091979902) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 266 84 82 35 350 6 42 cML_o6 rIL_o6 1797 40 194 45306035 2091979902 = (51498215, 2941396542) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 266 84 82 35 350 6 42 cML_o6 rIL_o6 1797 40 154 51498215 2941396542 = (54823830, 3525769607) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 266 84 82 35 350 6 42 cML_o6 rIL_o6 1797 40 114 54823830 3525769607 = (55725920, 3717124899) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 266 84 82 35 350 6 42 cML_o6 rIL_o6 1797 40 74 55725920 3717124899 = (55741992, 3721103080) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 266 84 82 35 350 6 42 cML_o6 rIL_o6 1797 40 34 55741992 3721103080 = (55741992, 3721103080) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 266 84 82 35 350 6 42 cML_o6 rIL_o6 1797 34 0 55741992 3721103080 = (55741992, 3721103080) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 266 84 82 35 350 6 = (55741992, 3721103080) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 84 + 350 = 40 + 394 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 394 = 40 + 354 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 354 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win1.lo win1.hi 1 (win1.ones 6) = true := by
  change rowCheck 976 1100 1 ⟨197, 266, 84, 82, 35, 6, 285⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win1.o7: S=190, D=262, w=85, t=84, u=37, g=7, A=308
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1045, 1083, 1121, 1159, 1196, 1232, 1267, 1301, 1334, 1366, 1397, 1427, 1456, 1484, 1511, 1537, 1562, 1586, 1609, 1631, 1652, 1672, 1691, 1709, 1726, 1742, 1757, 1771, 1784, 1796, 1807, 1817, 1826, 1834, 1841, 1847, 1852, 1856, 1859]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852]
private theorem hMF_o7 : cFastB 85 84 37 347 84 85 = 1861 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1861 = 43 := by decide +kernel
private theorem hML_o7 : buildCMid 85 84 37 347 (nmin (262 + 1) 84) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1861 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 262 85 84 37 = (410393, 62180399, 22418246) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 190 85 84 37 80 183 0 = 993955 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 190 85 84 37 80 103 993955 = 8588245 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 190 85 84 37 80 23 8588245 = 21750266 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 190 85 84 37 23 0 21750266 = 22149316 := by decide +kernel
private theorem hTR_o7 : triRankFastB 190 262 85 84 37 = 22149316 := by
  apply triRankFastB_of_chunk
  rw [show 262 + 1 = 80 + 183 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 183 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 262 85 84 37 347 7 43 cML_o7 rIL_o7 1861 40 392 0 0 = (1412901, 15543036) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 262 85 84 37 347 7 43 cML_o7 rIL_o7 1861 40 352 1412901 15543036 = (9880180, 142488698) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 262 85 84 37 347 7 43 cML_o7 rIL_o7 1861 40 312 9880180 142488698 = (24198902, 527030455) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 262 85 84 37 347 7 43 cML_o7 rIL_o7 1861 40 272 24198902 527030455 = (36150424, 1233906080) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 262 85 84 37 347 7 43 cML_o7 rIL_o7 1861 40 232 36150424 1233906080 = (45150124, 2119451760) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 262 85 84 37 347 7 43 cML_o7 rIL_o7 1861 40 192 45150124 2119451760 = (51172224, 2949240640) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 262 85 84 37 347 7 43 cML_o7 rIL_o7 1861 40 152 51172224 2949240640 = (54237262, 3489114780) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 262 85 84 37 347 7 43 cML_o7 rIL_o7 1861 40 112 54237262 3489114780 = (54944162, 3639069337) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 262 85 84 37 347 7 43 cML_o7 rIL_o7 1861 40 72 54944162 3639069337 = (54948102, 3640051656) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 262 85 84 37 347 7 43 cML_o7 rIL_o7 1861 40 32 54948102 3640051656 = (54948102, 3640051656) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 262 85 84 37 347 7 43 cML_o7 rIL_o7 1861 32 0 54948102 3640051656 = (54948102, 3640051656) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 262 85 84 37 347 7 = (54948102, 3640051656) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 85 + 347 = 40 + 392 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 392 = 40 + 352 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 352 = 40 + 312 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 312 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win1.lo win1.hi 1 (win1.ones 7) = true := by
  change rowCheck 976 1100 1 ⟨190, 262, 85, 84, 37, 7, 308⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win1.o8: S=139, D=189, w=60, t=60, u=26, g=8, A=14798
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 620, 645, 669, 692, 714, 735, 755, 774, 792, 809, 825, 840, 854, 867, 879, 890, 900, 909, 917, 924, 930, 935, 939, 942, 944]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916]
private theorem hMF_o8 : cFastB 60 60 26 249 60 60 = 945 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 945 = 30 := by decide +kernel
private theorem hML_o8 : buildCMid 60 60 26 249 (nmin (189 + 1) 60) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 945 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 189 60 60 26 = (151200, 16479540, 5823720) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 139 60 60 26 80 110 0 = 773326 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 139 60 60 26 80 30 773326 = 5539323 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 139 60 60 26 30 0 5539323 = 6119778 := by decide +kernel
private theorem hTR_o8 : triRankFastB 139 189 60 60 26 = 6119778 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 189 60 60 26 249 8 30 cML_o8 rIL_o8 945 40 269 0 0 = (972601, 11684251) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 189 60 60 26 249 8 30 cML_o8 rIL_o8 945 40 229 972601 11684251 = (5585149, 99487145) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 189 60 60 26 249 8 30 cML_o8 rIL_o8 945 40 189 5585149 99487145 = (9761154, 301716323) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 189 60 60 26 249 8 30 cML_o8 rIL_o8 945 40 149 9761154 301716323 = (12429814, 535505983) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 189 60 60 26 249 8 30 cML_o8 rIL_o8 945 40 109 12429814 535505983 = (13594124, 681501959) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 189 60 60 26 249 8 30 cML_o8 rIL_o8 945 40 69 13594124 681501959 = (13710086, 699843647) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 189 60 60 26 249 8 30 cML_o8 rIL_o8 945 40 29 13710086 699843647 = (13710086, 699843647) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 189 60 60 26 249 8 30 cML_o8 rIL_o8 945 29 0 13710086 699843647 = (13710086, 699843647) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 189 60 60 26 249 8 = (13710086, 699843647) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 60 + 249 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  exact hPK_o8_7
private theorem row_o8_ok : rowCheck win1.lo win1.hi 1 (win1.ones 8) = true := by
  change rowCheck 976 1100 1 ⟨139, 189, 60, 60, 26, 8, 14798⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win1.o9: S=119, D=162, w=51, t=51, u=23, g=1, A=765
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673]
private theorem hMF_o9 : cFastB 51 51 23 213 51 51 = 696 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 696 = 26 := by decide +kernel
private theorem hML_o9 : buildCMid 51 51 23 213 (nmin (162 + 1) 51) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 696 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 162 51 51 23 = (95700, 8930840, 3142580) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 119 51 51 23 80 83 0 = 665666 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 119 51 51 23 80 3 665666 = 3317836 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 119 51 51 23 3 0 3317836 = 3319011 := by decide +kernel
private theorem hTR_o9 : triRankFastB 119 162 51 51 23 = 3319011 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 162 51 51 23 213 1 26 cML_o9 rIL_o9 696 40 224 0 0 = (853601, 4284264) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 162 51 51 23 213 1 26 cML_o9 rIL_o9 696 40 184 853601 4284264 = (4139355, 46840838) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 162 51 51 23 213 1 26 cML_o9 rIL_o9 696 40 144 4139355 46840838 = (6736118, 157660258) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 162 51 51 23 213 1 26 cML_o9 rIL_o9 696 40 104 6736118 157660258 = (8222798, 278512098) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 162 51 51 23 213 1 26 cML_o9 rIL_o9 696 40 64 8222798 278512098 = (8658217, 329282331) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 162 51 51 23 213 1 26 cML_o9 rIL_o9 696 40 24 8658217 329282331 = (8663572, 330077822) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 162 51 51 23 213 1 26 cML_o9 rIL_o9 696 24 0 8663572 330077822 = (8663572, 330077822) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 162 51 51 23 213 1 = (8663572, 330077822) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 51 + 213 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  exact hPK_o9_6
private theorem row_o9_ok : rowCheck win1.lo win1.hi 1 (win1.ones 9) = true := by
  change rowCheck 976 1100 1 ⟨119, 162, 51, 51, 23, 1, 765⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win1.h0: S=76, D=103, w=33, t=33, u=15, g=2, A=94
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 199, 213, 226, 238, 249, 259, 268, 276, 283, 289, 294, 298, 301, 303]
private def rIL_h0 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297]
private theorem hMF_h0 : cFastB 33 33 15 136 33 33 = 304 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 304 = 17 := by decide +kernel
private theorem hML_h0 : buildCMid 33 33 15 136 (nmin (103 + 1) 33) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 2 304 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 103 33 33 15 = (26600, 1581560, 563320) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 76 33 33 15 80 24 0 = 449263 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 76 33 33 15 24 0 449263 = 593553 := by decide +kernel
private theorem hTR_h0 : triRankFastB 76 103 33 33 15 = 593553 := by
  apply triRankFastB_of_chunk
  rw [show 103 + 1 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 103 33 33 15 136 2 17 cML_h0 rIL_h0 304 40 129 0 0 = (465141, 2993291) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 103 33 33 15 136 2 17 cML_h0 rIL_h0 304 40 89 465141 2993291 = (1192184, 21634847) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 103 33 33 15 136 2 17 cML_h0 rIL_h0 304 40 49 1192184 21634847 = (1442669, 36911294) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 103 33 33 15 136 2 17 cML_h0 rIL_h0 304 40 9 1442669 36911294 = (1446671, 37274557) := by decide +kernel
private theorem hPK_h0_4 : pluckerChunk 103 33 33 15 136 2 17 cML_h0 rIL_h0 304 9 0 1446671 37274557 = (1446671, 37274557) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 103 33 33 15 136 2 = (1446671, 37274557) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 33 + 136 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_3]
  exact hPK_h0_4
private theorem row_h0_ok : rowCheck win1.lo win1.hi 2 (win1.h0) = true := by
  change rowCheck 976 1100 2 ⟨76, 103, 33, 33, 15, 2, 94⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win1.h1: S=127, D=173, w=56, t=56, u=26, g=19, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836]
private theorem hMF_h1 : cFastB 56 56 26 229 56 56 = 837 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 56 56 26 229 (nmin (173 + 1) 56) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 19 837 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 173 56 56 26 = (122202, 12222432, 4414248) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 127 56 56 26 80 94 0 = 757182 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 127 56 56 26 80 14 757182 = 4428934 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 127 56 56 26 14 0 4428934 = 4494594 := by decide +kernel
private theorem hTR_h1 : triRankFastB 127 173 56 56 26 = 4494594 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 173 56 56 26 229 19 28 cML_h1 rIL_h1 837 40 245 0 0 = (811951, 18692259) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 173 56 56 26 229 19 28 cML_h1 rIL_h1 837 40 205 811951 18692259 = (4230823, 130885460) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 173 56 56 26 229 19 28 cML_h1 rIL_h1 837 40 165 4230823 130885460 = (6807043, 305438840) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 173 56 56 26 229 19 28 cML_h1 rIL_h1 837 40 125 6807043 305438840 = (8044144, 437007067) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 173 56 56 26 229 19 28 cML_h1 rIL_h1 837 40 85 8044144 437007067 = (8194894, 458087350) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 173 56 56 26 229 19 28 cML_h1 rIL_h1 837 40 45 8194894 458087350 = (8194894, 458087350) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 173 56 56 26 229 19 28 cML_h1 rIL_h1 837 40 5 8194894 458087350 = (8194894, 458087350) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 173 56 56 26 229 19 28 cML_h1 rIL_h1 837 5 0 8194894 458087350 = (8194894, 458087350) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 173 56 56 26 229 19 = (8194894, 458087350) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 56 + 229 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win1.lo win1.hi 2 (win1.h1) = true := by
  change rowCheck 976 1100 2 ⟨127, 173, 56, 56, 26, 19, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win1_ok : windowCheck win1 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
