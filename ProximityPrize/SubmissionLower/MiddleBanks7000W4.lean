import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win4.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=16939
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
private theorem row_o0_ok : rowCheck win4.lo win4.hi 1 (win4.ones 0) = true := by
  change rowCheck 1401 1600 1 ⟨108, 147, 47, 47, 21, 0, 16939⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win4.o1: S=115, D=156, w=50, t=50, u=23, g=1, A=15176
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647]
private theorem hMF_o1 : cFastB 50 50 23 206 50 50 = 672 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem hML_o1 : buildCMid 50 50 23 206 (nmin (156 + 1) 50) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 672 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 156 50 50 23 = (88704, 7989688, 2858048) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 115 50 50 23 80 77 0 = 686244 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 115 50 50 23 77 0 686244 = 2978601 := by decide +kernel
private theorem hTR_o1 : triRankFastB 115 156 50 50 23 = 2978601 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 40 216 0 0 = (817901, 4106730) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 40 176 817901 4106730 = (3864241, 44502220) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 40 136 3864241 44502220 = (6194872, 146147979) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 40 96 6194872 146147979 = (7452666, 249299229) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 40 56 7452666 249299229 = (7742486, 282941758) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 40 16 7742486 282941758 = (7742736, 282979374) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 16 0 7742736 282979374 = (7742736, 282979374) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 156 50 50 23 206 1 = (7742736, 282979374) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 50 + 206 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win4.lo win4.hi 1 (win4.ones 1) = true := by
  change rowCheck 1401 1600 1 ⟨115, 156, 50, 50, 23, 1, 15176⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win4.o2: S=122, D=166, w=53, t=53, u=23, g=2, A=255697
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 491, 513, 534, 554, 573, 591, 608, 624, 639, 653, 666, 678, 689, 699, 708, 716, 723, 729, 734, 738, 741, 743]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720]
private theorem hMF_o2 : cFastB 53 53 23 219 53 53 = 744 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 744 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 53 53 23 219 (nmin (166 + 1) 53) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 744 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 166 53 53 23 = (104532, 10013620, 3553896) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 122 53 53 23 80 87 0 = 700627 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 122 53 53 23 80 7 700627 = 3699855 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 122 53 53 23 7 0 3699855 = 3709725 := by decide +kernel
private theorem hTR_o2 : triRankFastB 122 166 53 53 23 = 3709725 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 166 53 53 23 219 2 27 cML_o2 rIL_o2 744 40 232 0 0 = (871451, 5244482) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 166 53 53 23 219 2 27 cML_o2 rIL_o2 744 40 192 871451 5244482 = (4389744, 53664530) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 166 53 53 23 219 2 27 cML_o2 rIL_o2 744 40 152 4389744 53664530 = (7241710, 176866344) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 166 53 53 23 219 2 27 cML_o2 rIL_o2 744 40 112 7241710 176866344 = (8907910, 313292024) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 166 53 53 23 219 2 27 cML_o2 rIL_o2 744 40 72 8907910 313292024 = (9436326, 375485636) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 166 53 53 23 219 2 27 cML_o2 rIL_o2 744 40 32 9436326 375485636 = (9447757, 377193813) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 166 53 53 23 219 2 27 cML_o2 rIL_o2 744 32 0 9447757 377193813 = (9447757, 377193813) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 166 53 53 23 219 2 = (9447757, 377193813) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 53 + 219 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win4.lo win4.hi 1 (win4.ones 2) = true := by
  change rowCheck 1401 1600 1 ⟨122, 166, 53, 53, 23, 2, 255697⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win4.o3: S=160, D=216, w=73, t=72, u=34, g=3, A=500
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
  change rowCheck 1401 1600 1 ⟨160, 216, 73, 72, 34, 3, 500⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win4.o4: S=174, D=237, w=81, t=81, u=33, g=4, A=617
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
  change rowCheck 1401 1600 1 ⟨174, 237, 81, 81, 33, 4, 617⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win4.o5: S=188, D=258, w=86, t=86, u=38, g=5, A=488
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
  change rowCheck 1401 1600 1 ⟨188, 258, 86, 86, 38, 5, 488⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win4.o6: S=145, D=197, w=63, t=63, u=28, g=6, A=45011
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 666, 693, 719, 744, 768, 791, 813, 834, 854, 873, 891, 908, 924, 939, 953, 966, 978, 989, 999, 1008, 1016, 1023, 1029, 1034, 1038, 1041, 1043]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026]
private theorem hMF_o6 : cFastB 63 63 28 260 63 63 = 1044 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1044 = 32 := by decide +kernel
private theorem hML_o6 : buildCMid 63 63 28 260 (nmin (197 + 1) 63) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1044 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 197 63 63 28 = (173826, 19766748, 7047348) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 145 63 63 28 80 118 0 = 825798 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 145 63 63 28 80 38 825798 = 6195262 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 145 63 63 28 38 0 6195262 = 7335109 := by decide +kernel
private theorem hTR_o6 : triRankFastB 145 197 63 63 28 = 7335109 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 197 63 63 28 260 6 32 cML_o6 rIL_o6 1044 40 283 0 0 = (1032101, 10332439) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 197 63 63 28 260 6 32 cML_o6 rIL_o6 1044 40 243 1032101 10332439 = (6259151, 93410265) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 197 63 63 28 260 6 32 cML_o6 rIL_o6 1044 40 203 6259151 93410265 = (11431521, 309048419) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 197 63 63 28 260 6 32 cML_o6 rIL_o6 1044 40 163 11431521 309048419 = (14955841, 592636819) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 197 63 63 28 260 6 32 cML_o6 rIL_o6 1044 40 123 14955841 592636819 = (16810170, 813291045) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 197 63 63 28 260 6 32 cML_o6 rIL_o6 1044 40 83 16810170 813291045 = (17217830, 875973175) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 197 63 63 28 260 6 32 cML_o6 rIL_o6 1044 40 43 17217830 875973175 = (17218336, 876069345) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 197 63 63 28 260 6 32 cML_o6 rIL_o6 1044 40 3 17218336 876069345 = (17218336, 876069345) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 197 63 63 28 260 6 32 cML_o6 rIL_o6 1044 3 0 17218336 876069345 = (17218336, 876069345) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 197 63 63 28 260 6 = (17218336, 876069345) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 63 + 260 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win4.lo win4.hi 1 (win4.ones 6) = true := by
  change rowCheck 1401 1600 1 ⟨145, 197, 63, 63, 28, 6, 45011⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win4.o7: S=169, D=234, w=71, t=69, u=32, g=7, A=3372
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
  change rowCheck 1401 1600 1 ⟨169, 234, 71, 69, 32, 7, 3372⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win4.o8: S=156, D=212, w=67, t=67, u=30, g=8, A=462686
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 743, 772, 800, 827, 853, 878, 902, 925, 947, 968, 988, 1007, 1025, 1042, 1058, 1073, 1087, 1100, 1112, 1123, 1133, 1142, 1150, 1157, 1163, 1168, 1172, 1175, 1177]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152]
private theorem hMF_o8 : cFastB 67 67 30 279 67 67 = 1178 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1178 = 34 := by decide +kernel
private theorem hML_o8 : buildCMid 67 67 30 279 (nmin (212 + 1) 67) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1178 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 212 67 67 30 = (211451, 25837663, 9129159) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 156 67 67 30 80 133 0 = 849300 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 156 67 67 30 80 53 849300 = 6836572 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 156 67 67 30 53 0 6836572 = 9611845 := by decide +kernel
private theorem hTR_o8 : triRankFastB 156 212 67 67 30 = 9611845 := by
  apply triRankFastB_of_chunk
  rw [show 212 + 1 = 80 + 133 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 133 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 212 67 67 30 279 8 34 cML_o8 rIL_o8 1178 40 306 0 0 = (1109451, 13322748) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 212 67 67 30 279 8 34 cML_o8 rIL_o8 1178 40 266 1109451 13322748 = (7097140, 116589389) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 212 67 67 30 279 8 34 cML_o8 rIL_o8 1178 40 226 7097140 116589389 = (13561843, 385127719) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 212 67 67 30 279 8 34 cML_o8 rIL_o8 1178 40 186 13561843 385127719 = (18175243, 755366339) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 212 67 67 30 279 8 34 cML_o8 rIL_o8 1178 40 146 18175243 755366339 = (20903843, 1080963359) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 212 67 67 30 279 8 34 cML_o8 rIL_o8 1178 40 106 20903843 1080963359 = (21828868, 1225337489) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 212 67 67 30 279 8 34 cML_o8 rIL_o8 1178 40 66 21828868 1225337489 = (21865513, 1232270725) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 212 67 67 30 279 8 34 cML_o8 rIL_o8 1178 40 26 21865513 1232270725 = (21865513, 1232270725) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 212 67 67 30 279 8 34 cML_o8 rIL_o8 1178 26 0 21865513 1232270725 = (21865513, 1232270725) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 212 67 67 30 279 8 = (21865513, 1232270725) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 67 + 279 = 40 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 306 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win4.lo win4.hi 1 (win4.ones 8) = true := by
  change rowCheck 1401 1600 1 ⟨156, 212, 67, 67, 30, 8, 462686⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win4.o9: S=127, D=173, w=55, t=55, u=25, g=1, A=793
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781]
private theorem hMF_o9 : cFastB 55 55 25 228 55 55 = 806 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_o9 : buildCMid 55 55 25 228 (nmin (173 + 1) 55) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 806 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 173 55 55 25 = (118079, 11782511, 4184830) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 127 55 55 25 80 94 0 = 720106 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 127 55 55 25 80 14 720106 = 4291274 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 127 55 55 25 14 0 4291274 = 4356934 := by decide +kernel
private theorem hTR_o9 : triRankFastB 127 173 55 55 25 = 4356934 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 173 55 55 25 228 1 28 cML_o9 rIL_o9 806 40 243 0 0 = (919051, 4609743) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 173 55 55 25 228 1 28 cML_o9 rIL_o9 806 40 203 919051 4609743 = (4887222, 51321740) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 173 55 55 25 228 1 28 cML_o9 rIL_o9 806 40 163 4887222 51321740 = (8325743, 183916233) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 173 55 55 25 228 1 28 cML_o9 rIL_o9 806 40 123 8325743 183916233 = (10487863, 350736373) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 173 55 55 25 228 1 28 cML_o9 rIL_o9 806 40 83 10487863 350736373 = (11378324, 452475267) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 173 55 55 25 228 1 28 cML_o9 rIL_o9 806 40 43 11378324 452475267 = (11451163, 463094897) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 173 55 55 25 228 1 28 cML_o9 rIL_o9 806 40 3 11451163 463094897 = (11451163, 463094897) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 173 55 55 25 228 1 28 cML_o9 rIL_o9 806 3 0 11451163 463094897 = (11451163, 463094897) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 173 55 55 25 228 1 = (11451163, 463094897) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 55 + 228 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win4.lo win4.hi 1 (win4.ones 9) = true := by
  change rowCheck 1401 1600 1 ⟨127, 173, 55, 55, 25, 1, 793⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win4.h0: S=57, D=77, w=24, t=24, u=12, g=1, A=98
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
  change rowCheck 1401 1600 2 ⟨57, 77, 24, 24, 12, 1, 98⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win4.h1: S=147, D=200, w=65, t=65, u=31, g=20, A=167
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 655, 685, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117, 1119]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814, 852, 891, 930, 970, 1010, 1051, 1092]
private theorem hMF_h1 : cFastB 65 65 31 265 65 65 = 1120 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 1120 = 33 := by decide +kernel
private theorem hML_h1 : buildCMid 65 65 31 265 (nmin (200 + 1) 65) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 20 1120 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 200 65 65 31 = (188720, 21833840, 7929504) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 147 65 65 31 80 121 0 = 878610 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 147 65 65 31 80 41 878610 = 6613529 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 147 65 65 31 41 0 6613529 = 8033379 := by decide +kernel
private theorem hTR_h1 : triRankFastB 147 200 65 65 31 = 8033379 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 200 65 65 31 265 20 33 cML_h1 rIL_h1 1120 40 290 0 0 = (966651, 23212824) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 200 65 65 31 265 20 33 cML_h1 rIL_h1 1120 40 250 966651 23212824 = (5950949, 174876115) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 200 65 65 31 265 20 33 cML_h1 rIL_h1 1120 40 210 5950949 174876115 = (10741907, 465679577) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 200 65 65 31 265 20 33 cML_h1 rIL_h1 1120 40 170 10741907 465679577 = (13740987, 766125737) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 200 65 65 31 265 20 33 cML_h1 rIL_h1 1120 40 130 13740987 766125737 = (14958067, 934366538) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 200 65 65 31 265 20 33 cML_h1 rIL_h1 1120 40 90 14958067 934366538 = (15033747, 947406283) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 200 65 65 31 265 20 33 cML_h1 rIL_h1 1120 40 50 15033747 947406283 = (15033747, 947406283) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 200 65 65 31 265 20 33 cML_h1 rIL_h1 1120 40 10 15033747 947406283 = (15033747, 947406283) := by decide +kernel
private theorem hPK_h1_8 : pluckerChunk 200 65 65 31 265 20 33 cML_h1 rIL_h1 1120 10 0 15033747 947406283 = (15033747, 947406283) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 200 65 65 31 265 20 = (15033747, 947406283) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 65 + 265 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_7]
  exact hPK_h1_8
private theorem row_h1_ok : rowCheck win4.lo win4.hi 2 (win4.h1) = true := by
  change rowCheck 1401 1600 2 ⟨147, 200, 65, 65, 31, 20, 167⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win4_ok : windowCheck win4 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
