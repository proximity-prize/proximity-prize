import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win4.o0: S=106, D=144, w=46, t=46, u=21, g=0, A=32141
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
private theorem row_o0_ok : rowCheck win4.lo win4.hi 1 (win4.ones 0) = true := by
  change rowCheck 1401 1600 1 ⟨106, 144, 46, 46, 21, 0, 32141⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win4.o1: S=113, D=154, w=49, t=49, u=22, g=1, A=49410
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 413, 434, 454, 473, 491, 508, 524, 539, 553, 566, 578, 589, 599, 608, 616, 623, 629, 634, 638, 641, 643]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622]
private theorem hMF_o1 : cFastB 49 49 22 203 49 49 = 644 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 644 = 25 := by decide +kernel
private theorem hML_o1 : buildCMid 49 49 22 203 (nmin (154 + 1) 49) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 644 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 154 49 49 22 = (84042, 7465570, 2649002) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 113 49 49 22 80 75 0 = 650884 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 113 49 49 22 75 0 650884 = 2759665 := by decide +kernel
private theorem hTR_o1 : triRankFastB 113 154 49 49 22 = 2759665 := by
  apply triRankFastB_of_chunk
  rw [show 154 + 1 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 154 49 49 22 203 1 25 cML_o1 rIL_o1 644 40 212 0 0 = (806001, 4047552) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 154 49 49 22 203 1 25 cML_o1 rIL_o1 644 40 172 806001 4047552 = (3700622, 43608252) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 154 49 49 22 203 1 25 cML_o1 rIL_o1 644 40 132 3700622 43608252 = (5864791, 140455941) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 154 49 49 22 203 1 25 cML_o1 rIL_o1 644 40 92 5864791 140455941 = (7000146, 234761571) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 154 49 49 22 203 1 25 cML_o1 rIL_o1 644 40 52 7000146 234761571 = (7231486, 261717880) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 154 49 49 22 203 1 25 cML_o1 rIL_o1 644 40 12 7231486 261717880 = (7231486, 261717880) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 154 49 49 22 203 1 25 cML_o1 rIL_o1 644 12 0 7231486 261717880 = (7231486, 261717880) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 154 49 49 22 203 1 = (7231486, 261717880) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 49 + 203 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win4.lo win4.hi 1 (win4.ones 1) = true := by
  change rowCheck 1401 1600 1 ⟨113, 154, 49, 49, 22, 1, 49410⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win4.o2: S=121, D=164, w=53, t=52, u=23, g=2, A=25673
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 491, 513, 534, 554, 573, 591, 608, 624, 639, 653, 666, 678, 689, 699, 708, 716, 723, 729, 734, 738, 741]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720]
private theorem hMF_o2 : cFastB 53 52 23 217 52 53 = 743 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 743 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 53 52 23 217 (nmin (164 + 1) 52) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 743 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 164 53 52 23 = (102932, 9755204, 3496016) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 121 53 52 23 80 85 0 = 726328 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 121 53 52 23 80 5 726328 = 3631402 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 121 53 52 23 5 0 3631402 = 3635532 := by decide +kernel
private theorem hTR_o2 : triRankFastB 121 164 53 52 23 = 3635532 := by
  apply triRankFastB_of_chunk
  rw [show 164 + 1 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 164 53 52 23 217 2 27 cML_o2 rIL_o2 743 40 230 0 0 = (859551, 5173404) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 164 53 52 23 217 2 27 cML_o2 rIL_o2 743 40 190 859551 5173404 = (4319624, 52822840) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 164 53 52 23 217 2 27 cML_o2 rIL_o2 743 40 150 4319624 52822840 = (7107800, 173312970) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 164 53 52 23 217 2 27 cML_o2 rIL_o2 743 40 110 7107800 173312970 = (8711620, 304558390) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 164 53 52 23 217 2 27 cML_o2 rIL_o2 743 40 70 8711620 304558390 = (9190916, 360804557) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 164 53 52 23 217 2 27 cML_o2 rIL_o2 743 40 30 9190916 360804557 = (9198079, 361874780) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 164 53 52 23 217 2 27 cML_o2 rIL_o2 743 30 0 9198079 361874780 = (9198079, 361874780) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 164 53 52 23 217 2 = (9198079, 361874780) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 53 + 217 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win4.lo win4.hi 1 (win4.ones 2) = true := by
  change rowCheck 1401 1600 1 ⟨121, 164, 53, 52, 23, 2, 25673⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win4.o3: S=160, D=216, w=73, t=72, u=34, g=3, A=462
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 839, 872, 904, 935, 965, 994, 1022, 1049, 1075, 1100, 1124, 1147, 1169, 1190, 1210, 1229, 1247, 1264, 1280, 1295, 1309, 1322, 1334, 1345, 1355, 1364, 1372, 1379, 1385, 1390, 1394, 1397]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388]
private theorem hMF_o3 : cFastB 73 72 34 289 72 73 = 1399 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1399 = 37 := by decide +kernel
private theorem hML_o3 : buildCMid 73 72 34 289 (nmin (216 + 1) 72) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1399 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 216 73 72 34 = (252556, 31717892, 11890818) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 160 73 72 34 80 137 0 = 1105921 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 160 73 72 34 80 57 1105921 = 8230014 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 160 73 72 34 57 0 8230014 = 11740302 := by decide +kernel
private theorem hTR_o3 : triRankFastB 160 216 73 72 34 = 11740302 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 216 73 72 34 289 3 37 cML_o3 rIL_o3 1399 40 322 0 0 = (1163001, 8148894) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 216 73 72 34 289 3 37 cML_o3 rIL_o3 1399 40 282 1163001 8148894 = (7849173, 83375750) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 216 73 72 34 289 3 37 cML_o3 rIL_o3 1399 40 242 7849173 83375750 = (16384141, 319132815) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 216 73 72 34 289 3 37 cML_o3 rIL_o3 1399 40 202 16384141 319132815 = (22915636, 726945040) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 216 73 72 34 289 3 37 cML_o3 rIL_o3 1399 40 162 22915636 726945040 = (27211616, 1163579660) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 216 73 72 34 289 3 37 cML_o3 rIL_o3 1399 40 122 27211616 1163579660 = (29289761, 1453600421) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 216 73 72 34 289 3 37 cML_o3 rIL_o3 1399 40 82 29289761 1453600421 = (29670781, 1519837827) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 216 73 72 34 289 3 37 cML_o3 rIL_o3 1399 40 42 29670781 1519837827 = (29670792, 1519840185) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 216 73 72 34 289 3 37 cML_o3 rIL_o3 1399 40 2 29670792 1519840185 = (29670792, 1519840185) := by decide +kernel
private theorem hPK_o3_9 : pluckerChunk 216 73 72 34 289 3 37 cML_o3 rIL_o3 1399 2 0 29670792 1519840185 = (29670792, 1519840185) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 216 73 72 34 289 3 = (29670792, 1519840185) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 73 + 289 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_8]
  exact hPK_o3_9
private theorem row_o3_ok : rowCheck win4.lo win4.hi 1 (win4.ones 3) = true := by
  change rowCheck 1401 1600 1 ⟨160, 216, 73, 72, 34, 3, 462⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win4.o4: S=174, D=237, w=81, t=81, u=33, g=4, A=565
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 867, 901, 935, 969, 1003, 1037, 1071, 1105, 1138, 1170, 1201, 1231, 1260, 1288, 1315, 1341, 1366, 1390, 1413, 1435, 1456, 1476, 1495, 1513, 1530, 1546, 1561, 1575, 1588, 1600, 1611, 1621, 1630, 1638, 1645, 1651, 1656, 1660, 1663, 1665]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651]
private theorem hMF_o4 : cFastB 81 81 33 318 81 81 = 1666 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1666 = 40 := by decide +kernel
private theorem hML_o4 : buildCMid 81 81 33 318 (nmin (237 + 1) 81) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1666 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 237 81 81 33 = (329035, 45406830, 16968805) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 174 81 81 33 80 158 0 = 1161491 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 174 81 81 33 80 78 1161491 = 8950512 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 174 81 81 33 78 0 8950512 = 16398487 := by decide +kernel
private theorem hTR_o4 : triRankFastB 174 237 81 81 33 = 16398487 := by
  apply triRankFastB_of_chunk
  rw [show 237 + 1 = 80 + 158 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 158 = 80 + 78 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 237 81 81 33 318 4 40 cML_o4 rIL_o4 1666 40 359 0 0 = (1282001, 10260675) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 237 81 81 33 318 4 40 cML_o4 rIL_o4 1666 40 319 1282001 10260675 = (8850305, 101612278) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 237 81 81 33 318 4 40 cML_o4 rIL_o4 1666 40 279 8850305 101612278 = (20335553, 389062725) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 237 81 81 33 318 4 40 cML_o4 rIL_o4 1666 40 239 20335553 389062725 = (29627324, 919217543) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 237 81 81 33 318 4 40 cML_o4 rIL_o4 1666 40 199 29627324 919217543 = (36276044, 1558572843) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 237 81 81 33 318 4 40 cML_o4 rIL_o4 1666 40 159 36276044 1558572843 = (40259313, 2096769285) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 237 81 81 33 318 4 40 cML_o4 rIL_o4 1666 40 119 40259313 2096769285 = (41745913, 2352875864) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 237 81 81 33 318 4 40 cML_o4 rIL_o4 1666 40 79 41745913 2352875864 = (41861639, 2376725234) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 237 81 81 33 318 4 40 cML_o4 rIL_o4 1666 40 39 41861639 2376725234 = (41861639, 2376725234) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 237 81 81 33 318 4 40 cML_o4 rIL_o4 1666 39 0 41861639 2376725234 = (41861639, 2376725234) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 237 81 81 33 318 4 = (41861639, 2376725234) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 81 + 318 = 40 + 359 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 359 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win4.lo win4.hi 1 (win4.ones 4) = true := by
  change rowCheck 1401 1600 1 ⟨174, 237, 81, 81, 33, 4, 565⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win4.o5: S=188, D=258, w=86, t=86, u=38, g=5, A=457
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1092, 1131, 1170, 1208, 1245, 1281, 1316, 1350, 1383, 1415, 1446, 1476, 1505, 1533, 1560, 1586, 1611, 1635, 1658, 1680, 1701, 1721, 1740, 1758, 1775, 1791, 1806, 1820, 1833, 1845, 1856, 1866, 1875, 1883, 1890, 1896, 1901, 1905, 1908, 1910]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761, 1804, 1847, 1891]
private theorem hMF_o5 : cFastB 86 86 38 344 86 86 = 1911 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1911 = 43 := by decide +kernel
private theorem hML_o5 : buildCMid 86 86 38 344 (nmin (258 + 1) 86) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1911 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 258 86 86 38 = (412776, 61810658, 22833772) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 188 86 86 38 80 179 0 = 1123608 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 188 86 86 38 80 99 1123608 = 9192260 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 188 86 86 38 80 19 9192260 = 21846685 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 188 86 86 38 19 0 21846685 = 22078770 := by decide +kernel
private theorem hTR_o5 : triRankFastB 188 258 86 86 38 = 22078770 := by
  apply triRankFastB_of_chunk
  rw [show 258 + 1 = 80 + 179 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 179 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 258 86 86 38 344 5 43 cML_o5 rIL_o5 1911 40 390 0 0 = (1401001, 12610456) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 258 86 86 38 344 5 43 cML_o5 rIL_o5 1911 40 350 1401001 12610456 = (9792232, 121614591) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 258 86 86 38 344 5 43 cML_o5 rIL_o5 1911 40 310 9792232 121614591 = (24364518, 465466531) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 258 86 86 38 344 5 43 cML_o5 rIL_o5 1911 40 270 24364518 465466531 = (36705286, 1128533984) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 258 86 86 38 344 5 43 cML_o5 rIL_o5 1911 40 230 36705286 1128533984 = (46042306, 1992412404) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 258 86 86 38 344 5 43 cML_o5 rIL_o5 1911 40 190 46042306 1992412404 = (52321726, 2820506824) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 258 86 86 38 344 5 43 cML_o5 rIL_o5 1911 40 150 52321726 2820506824 = (55567906, 3372887573) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 258 86 86 38 344 5 43 cML_o5 rIL_o5 1911 40 110 55567906 3372887573 = (56371546, 3538616350) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 258 86 86 38 344 5 43 cML_o5 rIL_o5 1911 40 70 56371546 3538616350 = (56379706, 3540595604) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 258 86 86 38 344 5 43 cML_o5 rIL_o5 1911 40 30 56379706 3540595604 = (56379706, 3540595604) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 258 86 86 38 344 5 43 cML_o5 rIL_o5 1911 30 0 56379706 3540595604 = (56379706, 3540595604) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 258 86 86 38 344 5 = (56379706, 3540595604) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 86 + 344 = 40 + 390 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 390 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win4.lo win4.hi 1 (win4.ones 5) = true := by
  change rowCheck 1401 1600 1 ⟨188, 258, 86, 86, 38, 5, 457⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win4.o6: S=143, D=194, w=62, t=62, u=28, g=6, A=18860
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012, 1014]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993]
private theorem hMF_o6 : cFastB 62 62 28 256 62 62 = 1015 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1015 = 31 := by decide +kernel
private theorem hML_o6 : buildCMid 62 62 28 256 (nmin (194 + 1) 62) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1015 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 194 62 62 28 = (166460, 18639460, 6650280) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 143 62 62 28 80 115 0 = 822226 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 143 62 62 28 80 35 822226 = 6035474 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 143 62 62 28 35 0 6035474 = 6942275 := by decide +kernel
private theorem hTR_o6 : triRankFastB 143 194 62 62 28 = 6942275 := by
  apply triRankFastB_of_chunk
  rw [show 194 + 1 = 80 + 115 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 115 = 80 + 35 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 194 62 62 28 256 6 31 cML_o6 rIL_o6 1015 40 278 0 0 = (1014251, 10154422) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 194 62 62 28 256 6 31 cML_o6 rIL_o6 1015 40 238 1014251 10154422 = (6066943, 91518689) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 194 62 62 28 256 6 31 cML_o6 rIL_o6 1015 40 198 6066943 91518689 = (10955127, 299733183) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 194 62 62 28 256 6 31 cML_o6 rIL_o6 1015 40 158 10955127 299733183 = (14236867, 567058963) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 194 62 62 28 256 6 31 cML_o6 rIL_o6 1015 40 118 14236867 567058963 = (15895868, 765806979) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 194 62 62 28 256 6 31 cML_o6 rIL_o6 1015 40 78 15895868 765806979 = (16206958, 813679779) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 194 62 62 28 256 6 31 cML_o6 rIL_o6 1015 40 38 16206958 813679779 = (16206958, 813679779) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 194 62 62 28 256 6 31 cML_o6 rIL_o6 1015 38 0 16206958 813679779 = (16206958, 813679779) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 194 62 62 28 256 6 = (16206958, 813679779) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 62 + 256 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win4.lo win4.hi 1 (win4.ones 6) = true := by
  change rowCheck 1401 1600 1 ⟨143, 194, 62, 62, 28, 6, 18860⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win4.o7: S=169, D=234, w=71, t=69, u=32, g=7, A=2252
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 824, 855, 885, 914, 942, 969, 995, 1020, 1044, 1067, 1089, 1110, 1130, 1149, 1167, 1184, 1200, 1215, 1229, 1242, 1254, 1265, 1275, 1284, 1292, 1299, 1305, 1310, 1314]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285]
private theorem hMF_o7 : cFastB 71 69 32 305 69 71 = 1317 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1317 = 36 := by decide +kernel
private theorem hML_o7 : buildCMid 71 69 32 305 (nmin (234 + 1) 69) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1317 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 234 71 69 32 = (262846, 35262110, 12037723) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 169 71 69 32 80 155 0 = 708728 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 169 71 69 32 80 75 708728 = 6608293 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 169 71 69 32 75 0 6608293 = 12711717 := by decide +kernel
private theorem hTR_o7 : triRankFastB 169 234 71 69 32 = 12711717 := by
  apply triRankFastB_of_chunk
  rw [show 234 + 1 = 80 + 155 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 155 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 234 71 69 32 305 7 36 cML_o7 rIL_o7 1317 40 336 0 0 = (1246301, 13714944) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 234 71 69 32 305 7 36 cML_o7 rIL_o7 1317 40 296 1246301 13714944 = (8345071, 124198325) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 234 71 69 32 305 7 36 cML_o7 rIL_o7 1317 40 256 8345071 124198325 = (16914254, 435897767) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 234 71 69 32 305 7 36 cML_o7 rIL_o7 1317 40 216 16914254 435897767 = (23462314, 921471347) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 234 71 69 32 305 7 36 cML_o7 rIL_o7 1317 40 176 23462314 921471347 = (27903174, 1426048127) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 234 71 69 32 305 7 36 cML_o7 rIL_o7 1317 40 136 27903174 1426048127 = (30238584, 1781356905) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 234 71 69 32 305 7 36 cML_o7 rIL_o7 1317 40 96 30238584 1781356905 = (30778084, 1882506382) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 234 71 69 32 305 7 36 cML_o7 rIL_o7 1317 40 56 30778084 1882506382 = (30780027, 1882940951) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 234 71 69 32 305 7 36 cML_o7 rIL_o7 1317 40 16 30780027 1882940951 = (30780027, 1882940951) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 234 71 69 32 305 7 36 cML_o7 rIL_o7 1317 16 0 30780027 1882940951 = (30780027, 1882940951) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 234 71 69 32 305 7 = (30780027, 1882940951) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 71 + 305 = 40 + 336 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 336 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win4.lo win4.hi 1 (win4.ones 7) = true := by
  change rowCheck 1401 1600 1 ⟨169, 234, 71, 69, 32, 7, 2252⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win4.o8: S=153, D=208, w=66, t=66, u=30, g=8, A=36043
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 712, 741, 769, 796, 822, 847, 871, 894, 916, 937, 957, 976, 994, 1011, 1027, 1042, 1056, 1069, 1081, 1092, 1102, 1111, 1119, 1126, 1132, 1137, 1141, 1144, 1146]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117]
private theorem hMF_o8 : cFastB 66 66 30 274 66 66 = 1147 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1147 = 33 := by decide +kernel
private theorem hML_o8 : buildCMid 66 66 30 274 (nmin (208 + 1) 66) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1147 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 208 66 66 30 = (201872, 24214317, 8594378) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 153 66 66 30 80 129 0 = 846136 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 153 66 66 30 80 49 846136 = 6717071 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 153 66 66 30 49 0 6717071 = 8989830 := by decide +kernel
private theorem hTR_o8 : triRankFastB 153 208 66 66 30 = 8989830 := by
  apply triRankFastB_of_chunk
  rw [show 208 + 1 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 208 66 66 30 274 8 33 cML_o8 rIL_o8 1147 40 300 0 0 = (1085651, 13037792) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 208 66 66 30 274 8 33 cML_o8 rIL_o8 1147 40 260 1085651 13037792 = (6865605, 113744281) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 208 66 66 30 274 8 33 cML_o8 rIL_o8 1147 40 220 6865605 113744281 = (12957004, 372095128) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 208 66 66 30 274 8 33 cML_o8 rIL_o8 1147 40 180 12957004 372095128 = (17240144, 720056428) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 208 66 66 30 274 8 33 cML_o8 rIL_o8 1147 40 140 17240144 720056428 = (19688084, 1014265728) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 208 66 66 30 274 8 33 cML_o8 rIL_o8 1147 40 100 19688084 1014265728 = (20419904, 1128733616) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 208 66 66 30 274 8 33 cML_o8 rIL_o8 1147 40 60 20419904 1128733616 = (20434793, 1131563194) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 208 66 66 30 274 8 33 cML_o8 rIL_o8 1147 40 20 20434793 1131563194 = (20434793, 1131563194) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 208 66 66 30 274 8 33 cML_o8 rIL_o8 1147 20 0 20434793 1131563194 = (20434793, 1131563194) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 208 66 66 30 274 8 = (20434793, 1131563194) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 66 + 274 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win4.lo win4.hi 1 (win4.ones 8) = true := by
  change rowCheck 1401 1600 1 ⟨153, 208, 66, 66, 30, 8, 36043⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win4.o9: S=124, D=169, w=54, t=54, u=25, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753]
private theorem hMF_o9 : cFastB 54 54 25 223 54 54 = 780 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem hML_o9 : buildCMid 54 54 25 223 (nmin (169 + 1) 54) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 780 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 169 54 54 25 = (111540, 10879765, 3885245) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 124 54 54 25 80 90 0 = 715360 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 124 54 54 25 80 10 715360 = 3986886 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 124 54 54 25 10 0 3986886 = 4012681 := by decide +kernel
private theorem hTR_o9 : triRankFastB 124 169 54 54 25 = 4012681 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 169 54 54 25 223 1 27 cML_o9 rIL_o9 780 40 237 0 0 = (895251, 4491387) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 169 54 54 25 223 1 27 cML_o9 rIL_o9 780 40 197 895251 4491387 = (4663687, 49753949) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 169 54 54 25 223 1 27 cML_o9 rIL_o9 780 40 157 4663687 49753949 = (7850266, 175609976) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 169 54 54 25 223 1 27 cML_o9 rIL_o9 780 40 117 7850266 175609976 = (9798706, 327795776) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 169 54 54 25 223 1 27 cML_o9 rIL_o9 780 40 77 9798706 327795776 = (10528722, 411532742) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 169 54 54 25 223 1 27 cML_o9 rIL_o9 780 40 37 10528722 411532742 = (10567617, 417210847) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 169 54 54 25 223 1 27 cML_o9 rIL_o9 780 37 0 10567617 417210847 = (10567617, 417210847) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 169 54 54 25 223 1 = (10567617, 417210847) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 54 + 223 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  exact hPK_o9_6
private theorem row_o9_ok : rowCheck win4.lo win4.hi 1 (win4.ones 9) = true := by
  change rowCheck 1401 1600 1 ⟨124, 169, 54, 54, 25, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win4.h0: S=57, D=77, w=24, t=24, u=12, g=1, A=96
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 103, 114, 124, 133, 141, 148, 154, 159, 163, 166, 168]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166]
private theorem hMF_h0 : cFastB 24 24 12 101 24 24 = 169 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 169 = 13 := by decide +kernel
private theorem hML_h0 : buildCMid 24 24 12 101 (nmin (77 + 1) 24) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 169 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 77 24 24 12 = (11154, 493987, 172016) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 57 24 24 12 78 0 0 = 189101 := by decide +kernel
private theorem hTR_h0 : triRankFastB 57 77 24 24 12 = 189101 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 77 24 24 12 101 1 13 cML_h0 rIL_h0 169 40 85 0 0 = (244615, 1706828) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 77 24 24 12 101 1 13 cML_h0 rIL_h0 169 40 45 244615 1706828 = (452607, 8113232) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 77 24 24 12 101 1 13 cML_h0 rIL_h0 169 40 5 452607 8113232 = (465312, 8875141) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 77 24 24 12 101 1 13 cML_h0 rIL_h0 169 5 0 465312 8875141 = (465312, 8875141) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 77 24 24 12 101 1 = (465312, 8875141) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 24 + 101 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win4.lo win4.hi 2 (win4.h0) = true := by
  change rowCheck 1401 1600 2 ⟨57, 77, 24, 24, 12, 1, 96⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win4.h1: S=126, D=171, w=55, t=55, u=26, g=16, A=152
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782]
private theorem hMF_h1 : cFastB 55 55 26 226 55 55 = 810 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 55 55 26 226 (nmin (171 + 1) 55) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 810 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 171 55 55 26 = (117045, 11561805, 4157118) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 126 55 55 26 80 92 0 = 751904 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 126 55 55 26 80 12 751904 = 4254822 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 126 55 55 26 12 0 4254822 = 4297683 := by decide +kernel
private theorem hTR_h1 : triRankFastB 126 171 55 55 26 = 4297683 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 171 55 55 26 226 16 28 cML_h1 rIL_h1 810 40 241 0 0 = (817901, 16375245) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 171 55 55 26 226 16 28 cML_h1 rIL_h1 810 40 201 817901 16375245 = (4196885, 117709251) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 171 55 55 26 226 16 28 cML_h1 rIL_h1 810 40 161 4196885 117709251 = (6728325, 282315311) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 171 55 55 26 226 16 28 cML_h1 rIL_h1 810 40 121 6728325 282315311 = (7963804, 410328654) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 171 55 55 26 226 16 28 cML_h1 rIL_h1 810 40 81 7963804 410328654 = (8128817, 432943746) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 171 55 55 26 226 16 28 cML_h1 rIL_h1 810 40 41 8128817 432943746 = (8128817, 432943746) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 171 55 55 26 226 16 28 cML_h1 rIL_h1 810 40 1 8128817 432943746 = (8128817, 432943746) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 171 55 55 26 226 16 28 cML_h1 rIL_h1 810 1 0 8128817 432943746 = (8128817, 432943746) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 171 55 55 26 226 16 = (8128817, 432943746) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 55 + 226 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win4.lo win4.hi 2 (win4.h1) = true := by
  change rowCheck 1401 1600 2 ⟨126, 171, 55, 55, 26, 16, 152⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win4_ok : windowCheck win4 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
