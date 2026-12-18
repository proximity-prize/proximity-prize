import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win6.o0: S=106, D=144, w=46, t=46, u=21, g=0, A=45002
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
private theorem row_o0_ok : rowCheck win6.lo win6.hi 1 (win6.ones 0) = true := by
  change rowCheck 1841 2190 1 ⟨106, 144, 46, 46, 21, 0, 45002⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win6.o1: S=117, D=159, w=50, t=50, u=22, g=1, A=46763
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 436, 457, 477, 496, 514, 531, 547, 562, 576, 589, 601, 612, 622, 631, 639, 646, 652, 657, 661, 664, 666]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647]
private theorem hMF_o1 : cFastB 50 50 22 209 50 50 = 667 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 667 = 25 := by decide +kernel
private theorem hML_o1 : buildCMid 50 50 22 209 (nmin (159 + 1) 50) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 667 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 159 50 50 22 = (90045, 8246121, 2892342) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 117 50 50 22 80 80 0 = 655697 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 117 50 50 22 80 0 655697 = 3078836 := by decide +kernel
private theorem hTR_o1 : triRankFastB 117 159 50 50 22 = 3078836 := by
  apply triRankFastB_of_chunk
  rw [show 159 + 1 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 159 50 50 22 209 1 25 cML_o1 rIL_o1 667 40 219 0 0 = (835751, 4195497) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 159 50 50 22 209 1 25 cML_o1 rIL_o1 667 40 179 835751 4195497 = (3937464, 45578148) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 159 50 50 22 209 1 25 cML_o1 rIL_o1 667 40 139 3937464 45578148 = (6327435, 150268178) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 159 50 50 22 209 1 25 cML_o1 rIL_o1 667 40 99 6327435 150268178 = (7652536, 259375363) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 159 50 50 22 209 1 25 cML_o1 rIL_o1 667 40 59 7652536 259375363 = (7992986, 299199378) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 159 50 50 22 209 1 25 cML_o1 rIL_o1 667 40 19 7992986 299199378 = (7994270, 299391990) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 159 50 50 22 209 1 25 cML_o1 rIL_o1 667 19 0 7994270 299391990 = (7994270, 299391990) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 159 50 50 22 209 1 = (7994270, 299391990) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 50 + 209 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win6.lo win6.hi 1 (win6.ones 1) = true := by
  change rowCheck 1841 2190 1 ⟨117, 159, 50, 50, 22, 1, 46763⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win6.o2: S=124, D=169, w=54, t=54, u=27, g=2, A=48591
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 433, 459, 484, 508, 531, 553, 574, 594, 613, 631, 648, 664, 679, 693, 706, 718, 729, 739, 748, 756, 763, 769, 774, 778, 781, 783]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775]
private theorem hMF_o2 : cFastB 54 54 27 223 54 54 = 784 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 784 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 54 54 27 223 (nmin (169 + 1) 54) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 784 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 169 54 54 27 = (112112, 10935820, 3915702) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 124 54 54 27 80 90 0 = 719175 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 124 54 54 27 80 10 719175 = 4007334 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 124 54 54 27 10 0 4007334 = 4033129 := by decide +kernel
private theorem hTR_o2 : triRankFastB 124 169 54 54 27 = 4033129 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 169 54 54 27 223 2 28 cML_o2 rIL_o2 784 40 237 0 0 = (889301, 5351099) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 169 54 54 27 223 2 28 cML_o2 rIL_o2 784 40 197 889301 5351099 = (4633883, 55121194) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 169 54 54 27 223 2 28 cML_o2 rIL_o2 784 40 157 4633883 55121194 = (7761252, 186013566) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 169 54 54 27 223 2 28 cML_o2 rIL_o2 784 40 117 7761252 186013566 = (9640972, 337415966) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 169 54 54 27 223 2 28 cML_o2 rIL_o2 784 40 77 9640972 337415966 = (10304452, 414950430) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 169 54 54 27 223 2 28 cML_o2 rIL_o2 784 40 37 10304452 414950430 = (10330963, 418879918) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 169 54 54 27 223 2 28 cML_o2 rIL_o2 784 37 0 10330963 418879918 = (10330963, 418879918) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 169 54 54 27 223 2 = (10330963, 418879918) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 54 + 223 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win6.lo win6.hi 1 (win6.ones 2) = true := by
  change rowCheck 1841 2190 1 ⟨124, 169, 54, 54, 27, 2, 48591⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win6.o3: S=159, D=218, w=75, t=74, u=35, g=3, A=1166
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
  change rowCheck 1841 2190 1 ⟨159, 218, 75, 74, 35, 3, 1166⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win6.o4: S=175, D=239, w=78, t=77, u=34, g=4, A=771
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
  change rowCheck 1841 2190 1 ⟨175, 239, 78, 77, 34, 4, 771⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win6.o5: S=186, D=250, w=83, t=83, u=38, g=5, A=827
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
  change rowCheck 1841 2190 1 ⟨186, 250, 83, 83, 38, 5, 827⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win6.o6: S=188, D=258, w=81, t=80, u=36, g=6, A=1086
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
  change rowCheck 1841 2190 1 ⟨188, 258, 81, 80, 36, 6, 1086⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win6.o7: S=164, D=223, w=71, t=71, u=33, g=7, A=39051
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 798, 830, 861, 891, 920, 948, 975, 1001, 1026, 1050, 1073, 1095, 1116, 1136, 1155, 1173, 1190, 1206, 1221, 1235, 1248, 1260, 1271, 1281, 1290, 1298, 1305, 1311, 1316, 1320, 1323, 1325]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322]
private theorem hMF_o7 : cFastB 71 71 33 294 71 71 = 1326 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1326 = 36 := by decide +kernel
private theorem hML_o7 : buildCMid 71 71 33 294 (nmin (223 + 1) 71) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1326 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 223 71 71 33 = (249951, 32158373, 11468132) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 164 71 71 33 80 144 0 = 909132 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 164 71 71 33 80 64 909132 = 7422746 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 164 71 71 33 64 0 7422746 = 11915331 := by decide +kernel
private theorem hTR_o7 : triRankFastB 164 223 71 71 33 = 11915331 := by
  apply triRankFastB_of_chunk
  rw [show 223 + 1 = 80 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 144 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 223 71 71 33 294 7 36 cML_o7 rIL_o7 1326 40 325 0 0 = (1180851, 12996765) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 223 71 71 33 294 7 36 cML_o7 rIL_o7 1326 40 285 1180851 12996765 = (7883059, 117120237) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 223 71 71 33 294 7 36 cML_o7 rIL_o7 1326 40 245 7883059 117120237 = (15932788, 408181133) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 223 71 71 33 294 7 36 cML_o7 rIL_o7 1326 40 205 15932788 408181133 = (21950295, 852345835) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 223 71 71 33 294 7 36 cML_o7 rIL_o7 1326 40 165 21950295 852345835 = (25846215, 1293125255) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 223 71 71 33 294 7 36 cML_o7 rIL_o7 1326 40 125 25846215 1293125255 = (27638211, 1563832753) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 223 71 71 33 294 7 36 cML_o7 rIL_o7 1326 40 85 27638211 1563832753 = (27897204, 1611723772) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 223 71 71 33 294 7 36 cML_o7 rIL_o7 1326 40 45 27897204 1611723772 = (27897204, 1611723772) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 223 71 71 33 294 7 36 cML_o7 rIL_o7 1326 40 5 27897204 1611723772 = (27897204, 1611723772) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 223 71 71 33 294 7 36 cML_o7 rIL_o7 1326 5 0 27897204 1611723772 = (27897204, 1611723772) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 223 71 71 33 294 7 = (27897204, 1611723772) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 71 + 294 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 325 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win6.lo win6.hi 1 (win6.ones 7) = true := by
  change rowCheck 1841 2190 1 ⟨164, 223, 71, 71, 33, 7, 39051⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win6.o8: S=172, D=234, w=75, t=75, u=33, g=8, A=35717
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 867, 901, 934, 966, 997, 1027, 1056, 1084, 1111, 1137, 1162, 1186, 1209, 1231, 1252, 1272, 1291, 1309, 1326, 1342, 1357, 1371, 1384, 1396, 1407, 1417, 1426, 1434, 1441, 1447, 1452, 1456, 1459, 1461]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452]
private theorem hMF_o8 : cFastB 75 75 33 309 75 75 = 1462 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1462 = 38 := by decide +kernel
private theorem hML_o8 : buildCMid 75 75 33 309 (nmin (234 + 1) 75) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1462 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 234 75 75 33 = (288745, 39014201, 13933727) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 172 75 75 33 80 155 0 = 955614 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 172 75 75 33 80 75 955614 = 7850192 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 172 75 75 33 75 0 7850192 = 14406531 := by decide +kernel
private theorem hTR_o8 : triRankFastB 172 234 75 75 33 = 14406531 := by
  apply triRankFastB_of_chunk
  rw [show 234 + 1 = 80 + 155 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 155 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 234 75 75 33 309 8 38 cML_o8 rIL_o8 1462 40 344 0 0 = (1240351, 14890006) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 234 75 75 33 309 8 38 cML_o8 rIL_o8 1462 40 304 1240351 14890006 = (8475887, 132275373) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 234 75 75 33 309 8 38 cML_o8 rIL_o8 1462 40 264 8475887 132275373 = (17968223, 462352481) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 234 75 75 33 309 8 38 cML_o8 rIL_o8 1462 40 224 17968223 462352481 = (25260073, 985384845) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 234 75 75 33 309 8 38 cML_o8 rIL_o8 1462 40 184 25260073 985384845 = (30212993, 1536197305) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 234 75 75 33 309 8 38 cML_o8 rIL_o8 1462 40 144 30212993 1536197305 = (32829079, 1928088315) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 234 75 75 33 309 8 38 cML_o8 rIL_o8 1462 40 104 32829079 1928088315 = (33454309, 2044111365) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 234 75 75 33 309 8 38 cML_o8 rIL_o8 1462 40 64 33454309 2044111365 = (33457899, 2044907321) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 234 75 75 33 309 8 38 cML_o8 rIL_o8 1462 40 24 33457899 2044907321 = (33457899, 2044907321) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 234 75 75 33 309 8 38 cML_o8 rIL_o8 1462 24 0 33457899 2044907321 = (33457899, 2044907321) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 234 75 75 33 309 8 = (33457899, 2044907321) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 75 + 309 = 40 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 344 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win6.lo win6.hi 1 (win6.ones 8) = true := by
  change rowCheck 1841 2190 1 ⟨172, 234, 75, 75, 33, 8, 35717⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win6.o9: S=134, D=182, w=59, t=59, u=26, g=1, A=794
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897]
private theorem hMF_o9 : cFastB 59 59 26 241 59 59 = 918 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 918 = 30 := by decide +kernel
private theorem hML_o9 : buildCMid 59 59 26 241 (nmin (182 + 1) 59) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 918 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 182 59 59 26 = (140913, 14829525, 5341887) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 134 59 59 26 80 103 0 = 799820 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 134 59 59 26 80 23 799820 = 5217067 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 134 59 59 26 23 0 5217067 = 5487317 := by decide +kernel
private theorem hTR_o9 : triRankFastB 134 182 59 59 26 = 5487317 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 182 59 59 26 241 1 30 cML_o9 rIL_o9 918 40 260 0 0 = (972601, 4876044) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 182 59 59 26 241 1 30 cML_o9 rIL_o9 918 40 220 972601 4876044 = (5556867, 54943734) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 182 59 59 26 241 1 30 cML_o9 rIL_o9 918 40 180 5556867 54943734 = (9876354, 205403226) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 182 59 59 26 241 1 30 cML_o9 rIL_o9 918 40 140 9876354 205403226 = (12762434, 415881006) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 182 59 59 26 241 1 30 cML_o9 rIL_o9 918 40 100 12762434 415881006 = (14183983, 573606298) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 182 59 59 26 241 1 30 cML_o9 rIL_o9 918 40 60 14183983 573606298 = (14430394, 609155692) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 182 59 59 26 241 1 30 cML_o9 rIL_o9 918 40 20 14430394 609155692 = (14430394, 609155692) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 182 59 59 26 241 1 30 cML_o9 rIL_o9 918 20 0 14430394 609155692 = (14430394, 609155692) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 182 59 59 26 241 1 = (14430394, 609155692) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 59 + 241 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win6.lo win6.hi 1 (win6.ones 9) = true := by
  change rowCheck 1841 2190 1 ⟨134, 182, 59, 59, 26, 1, 794⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win6.h0: S=53, D=72, w=22, t=22, u=10, g=1, A=78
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
  change rowCheck 1841 2190 2 ⟨53, 72, 22, 22, 10, 1, 78⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win6.h1: S=116, D=158, w=50, t=50, u=23, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664]
private theorem hMF_h1 : cFastB 50 50 23 208 50 50 = 672 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem hML_h1 : buildCMid 50 50 23 208 (nmin (158 + 1) 50) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 672 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 158 50 50 23 = (90048, 8201368, 2902504) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 116 50 50 23 80 79 0 = 660612 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 116 50 50 23 79 0 660612 = 3039807 := by decide +kernel
private theorem hTR_h1 : triRankFastB 116 158 50 50 23 = 3039807 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 158 50 50 23 208 15 25 cML_h1 rIL_h1 672 40 218 0 0 = (746501, 14202676) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 158 50 50 23 208 15 25 cML_h1 rIL_h1 672 40 178 746501 14202676 = (3366568, 96517983) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 158 50 50 23 208 15 25 cML_h1 rIL_h1 672 40 138 3366568 96517983 = (5085608, 214006143) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 158 50 50 23 208 15 25 cML_h1 rIL_h1 672 40 98 5085608 214006143 = (5734668, 282567235) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 158 50 50 23 208 15 25 cML_h1 rIL_h1 672 40 58 5734668 282567235 = (5756172, 285540633) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 158 50 50 23 208 15 25 cML_h1 rIL_h1 672 40 18 5756172 285540633 = (5756172, 285540633) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 158 50 50 23 208 15 25 cML_h1 rIL_h1 672 18 0 5756172 285540633 = (5756172, 285540633) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 158 50 50 23 208 15 = (5756172, 285540633) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 50 + 208 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win6.lo win6.hi 2 (win6.h1) = true := by
  change rowCheck 1841 2190 2 ⟨116, 158, 50, 50, 23, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win6_ok : windowCheck win6 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
