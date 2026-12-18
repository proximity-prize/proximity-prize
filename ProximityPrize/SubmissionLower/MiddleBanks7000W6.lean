import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win6.o0: S=105, D=143, w=45, t=45, u=21, g=0, A=14793
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 340, 360, 379, 397, 414, 430, 445, 459, 472, 484, 495, 505, 514, 522, 529, 535, 540, 544, 547, 549]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529]
private theorem hMF_o0 : cFastB 45 45 21 188 45 45 = 550 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 550 = 23 := by decide +kernel
private theorem hML_o0 : buildCMid 45 45 21 188 (nmin (143 + 1) 45) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 550 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 143 45 45 21 = (66825, 5504400, 1939311) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 105 45 45 21 80 64 0 = 599743 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 105 45 45 21 64 0 599743 = 2045978 := by decide +kernel
private theorem hTR_o0 : triRankFastB 105 143 45 45 21 = 2045978 := by
  apply triRankFastB_of_chunk
  rw [show 143 + 1 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 143 45 45 21 188 0 23 cML_o0 rIL_o0 550 40 193 0 0 = (746501, 3005161) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 143 45 45 21 188 0 23 cML_o0 rIL_o0 550 40 153 746501 3005161 = (3078347, 34894605) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 143 45 45 21 188 0 23 cML_o0 rIL_o0 550 40 113 3078347 34894605 = (4690172, 109393774) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 143 45 45 21 188 0 23 cML_o0 rIL_o0 550 40 73 4690172 109393774 = (5424452, 170953402) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 143 45 45 21 188 0 23 cML_o0 rIL_o0 550 40 33 5424452 170953402 = (5504280, 180139052) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 143 45 45 21 188 0 23 cML_o0 rIL_o0 550 33 0 5504280 180139052 = (5504280, 180139052) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 143 45 45 21 188 0 = (5504280, 180139052) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 45 + 188 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win6.lo win6.hi 1 (win6.ones 0) = true := by
  change rowCheck 1601 1800 1 ⟨105, 143, 45, 45, 21, 0, 14793⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win6.o1: S=114, D=155, w=48, t=48, u=23, g=1, A=40509
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 371, 393, 414, 434, 453, 471, 488, 504, 519, 533, 546, 558, 569, 579, 588, 596, 603, 609, 614, 618, 621, 623]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622]
private theorem hMF_o1 : cFastB 48 48 23 203 48 48 = 624 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 624 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 48 48 23 203 (nmin (155 + 1) 48) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 624 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 155 48 48 23 = (82368, 7339436, 2555464) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 114 48 48 23 80 76 0 = 624287 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 114 48 48 23 76 0 624287 = 2749914 := by decide +kernel
private theorem hTR_o1 : triRankFastB 114 155 48 48 23 = 2749914 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 155 48 48 23 203 1 24 cML_o1 rIL_o1 624 40 211 0 0 = (811951, 4077141) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 155 48 48 23 203 1 24 cML_o1 rIL_o1 624 40 171 811951 4077141 = (3660143, 43903674) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 155 48 48 23 203 1 24 cML_o1 rIL_o1 624 40 131 3660143 43903674 = (5769443, 140407678) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 155 48 48 23 203 1 24 cML_o1 rIL_o1 624 40 91 5769443 140407678 = (6881309, 233934860) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 155 48 48 23 203 1 24 cML_o1 rIL_o1 624 40 51 6881309 233934860 = (7111299, 260975418) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 155 48 48 23 203 1 24 cML_o1 rIL_o1 624 40 11 7111299 260975418 = (7111301, 260975727) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 155 48 48 23 203 1 24 cML_o1 rIL_o1 624 11 0 7111301 260975727 = (7111301, 260975727) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 155 48 48 23 203 1 = (7111301, 260975727) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 48 + 203 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win6.lo win6.hi 1 (win6.ones 1) = true := by
  change rowCheck 1601 1800 1 ⟨114, 155, 48, 48, 23, 1, 40509⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win6.o2: S=120, D=163, w=52, t=52, u=23, g=2, A=21013
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 467, 489, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714, 717, 719]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693]
private theorem hMF_o2 : cFastB 52 52 23 215 52 52 = 720 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 720 = 26 := by decide +kernel
private theorem hML_o2 : buildCMid 52 52 23 215 (nmin (163 + 1) 52) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 720 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 163 52 52 23 = (99360, 9345300, 3320160) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 120 52 52 23 80 84 0 = 696366 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 120 52 52 23 80 4 696366 = 3474786 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 120 52 52 23 4 0 3474786 = 3477141 := by decide +kernel
private theorem hTR_o2 : triRankFastB 120 163 52 52 23 = 3477141 := by
  apply triRankFastB_of_chunk
  rw [show 163 + 1 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 163 52 52 23 215 2 26 cML_o2 rIL_o2 720 40 227 0 0 = (853601, 5137865) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 163 52 52 23 215 2 26 cML_o2 rIL_o2 720 40 187 853601 5137865 = (4209746, 52309950) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 163 52 52 23 215 2 26 cML_o2 rIL_o2 720 40 147 4209746 52309950 = (6867813, 169695377) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 163 52 52 23 215 2 26 cML_o2 rIL_o2 720 40 107 6867813 169695377 = (8377053, 294636017) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 163 52 52 23 215 2 26 cML_o2 rIL_o2 720 40 67 8377053 294636017 = (8805068, 345148073) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 163 52 52 23 215 2 26 cML_o2 rIL_o2 720 40 27 8805068 345148073 = (8809323, 345787865) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 163 52 52 23 215 2 26 cML_o2 rIL_o2 720 27 0 8809323 345787865 = (8809323, 345787865) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 163 52 52 23 215 2 = (8809323, 345787865) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 52 + 215 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win6.lo win6.hi 1 (win6.ones 2) = true := by
  change rowCheck 1601 1800 1 ⟨120, 163, 52, 52, 23, 2, 21013⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win6.o3: S=129, D=175, w=57, t=57, u=28, g=3, A=2959
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 492, 519, 545, 570, 594, 617, 639, 660, 680, 699, 717, 734, 750, 765, 779, 792, 804, 815, 825, 834, 842, 849, 855, 860, 864, 867, 869]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852]
private theorem hMF_o3 : cFastB 57 57 28 232 57 57 = 870 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 870 = 29 := by decide +kernel
private theorem hML_o3 : buildCMid 57 57 28 232 (nmin (175 + 1) 57) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 870 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 175 57 57 28 = (128325, 12994030, 4728885) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 129 57 57 28 80 96 0 = 797016 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 129 57 57 28 80 16 797016 = 4719041 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 129 57 57 28 16 0 4719041 = 4815125 := by decide +kernel
private theorem hTR_o3 : triRankFastB 129 175 57 57 28 = 4815125 := by
  apply triRankFastB_of_chunk
  rw [show 175 + 1 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 175 57 57 28 232 3 29 cML_o3 rIL_o3 870 40 249 0 0 = (919051, 6447845) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 175 57 57 28 232 3 29 cML_o3 rIL_o3 870 40 209 919051 6447845 = (5072630, 63467416) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 175 57 57 28 232 3 29 cML_o3 rIL_o3 870 40 169 5072630 63467416 = (8730343, 213801276) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 175 57 57 28 232 3 29 cML_o3 rIL_o3 870 40 129 8730343 213801276 = (11007783, 395479856) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 175 57 57 28 232 3 29 cML_o3 rIL_o3 870 40 89 11007783 395479856 = (11916689, 501617390) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 175 57 57 28 232 3 29 cML_o3 rIL_o3 870 40 49 11916689 501617390 = (11983003, 511462356) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 175 57 57 28 232 3 29 cML_o3 rIL_o3 870 40 9 11983003 511462356 = (11983003, 511462356) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 175 57 57 28 232 3 29 cML_o3 rIL_o3 870 9 0 11983003 511462356 = (11983003, 511462356) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 175 57 57 28 232 3 = (11983003, 511462356) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 57 + 232 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win6.lo win6.hi 1 (win6.ones 3) = true := by
  change rowCheck 1601 1800 1 ⟨129, 175, 57, 57, 28, 3, 2959⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win6.o4: S=153, D=207, w=71, t=71, u=35, g=4, A=901
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 737, 771, 804, 836, 867, 897, 926, 954, 981, 1007, 1032, 1056, 1079, 1101, 1122, 1142, 1161, 1179, 1196, 1212, 1227, 1241, 1254, 1266, 1277, 1287, 1296, 1304, 1311, 1317, 1322, 1326, 1329, 1331]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302]
private theorem hMF_o4 : cFastB 71 71 35 278 71 71 = 1332 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1332 = 36 := by decide +kernel
private theorem hML_o4 : buildCMid 71 71 35 278 (nmin (207 + 1) 71) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1332 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 207 71 71 35 = (229770, 27711816, 10541892) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 153 71 71 35 80 128 0 = 1099820 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 153 71 71 35 80 48 1099820 = 7920950 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 153 71 71 35 48 0 7920950 = 10158234 := by decide +kernel
private theorem hTR_o4 : triRankFastB 153 207 71 71 35 = 10158234 := by
  apply triRankFastB_of_chunk
  rw [show 207 + 1 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 207 71 71 35 278 4 36 cML_o4 rIL_o4 1332 40 309 0 0 = (1103501, 8837505) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 207 71 71 35 278 4 36 cML_o4 rIL_o4 1332 40 269 1103501 8837505 = (7330119, 86203066) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 207 71 71 35 278 4 36 cML_o4 rIL_o4 1332 40 229 7330119 86203066 = (14855794, 317267872) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 207 71 71 35 278 4 36 cML_o4 rIL_o4 1332 40 189 14855794 317267872 = (20404455, 688239540) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 207 71 71 35 278 4 36 cML_o4 rIL_o4 1332 40 149 20404455 688239540 = (23822535, 1050216580) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 207 71 71 35 278 4 36 cML_o4 rIL_o4 1332 40 109 23822535 1050216580 = (25180174, 1244363998) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 207 71 71 35 278 4 36 cML_o4 rIL_o4 1332 40 69 25180174 1244363998 = (25299986, 1265436844) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 207 71 71 35 278 4 36 cML_o4 rIL_o4 1332 40 29 25299986 1265436844 = (25299986, 1265436844) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 207 71 71 35 278 4 36 cML_o4 rIL_o4 1332 29 0 25299986 1265436844 = (25299986, 1265436844) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 207 71 71 35 278 4 = (25299986, 1265436844) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 71 + 278 = 40 + 309 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 309 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win6.lo win6.hi 1 (win6.ones 4) = true := by
  change rowCheck 1601 1800 1 ⟨153, 207, 71, 71, 35, 4, 901⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win6.o5: S=182, D=246, w=81, t=81, u=36, g=5, A=516
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 962, 999, 1036, 1072, 1107, 1141, 1174, 1206, 1237, 1267, 1296, 1324, 1351, 1377, 1402, 1426, 1449, 1471, 1492, 1512, 1531, 1549, 1566, 1582, 1597, 1611, 1624, 1636, 1647, 1657, 1666, 1674, 1681, 1687, 1692, 1696, 1699, 1701]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677]
private theorem hMF_o5 : cFastB 81 81 36 327 81 81 = 1702 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1702 = 41 := by decide +kernel
private theorem hML_o5 : buildCMid 81 81 36 327 (nmin (246 + 1) 81) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1702 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 246 81 81 36 = (351463, 50100072, 18324546) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 182 81 81 36 80 167 0 = 1143771 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 182 81 81 36 80 87 1143771 = 8979525 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 182 81 81 36 80 7 8979525 = 18609849 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 182 81 81 36 7 0 18609849 = 18624759 := by decide +kernel
private theorem hTR_o5 : triRankFastB 182 246 81 81 36 = 18624759 := by
  apply triRankFastB_of_chunk
  rw [show 246 + 1 = 80 + 167 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 167 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 246 81 81 36 327 5 41 cML_o5 rIL_o5 1702 40 368 0 0 = (1329601, 11969788) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 246 81 81 36 327 5 41 cML_o5 rIL_o5 1702 40 328 1329601 11969788 = (9244613, 114955082) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 246 81 81 36 327 5 41 cML_o5 rIL_o5 1702 40 288 9244613 114955082 = (21518405, 434387977) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 246 81 81 36 327 5 41 cML_o5 rIL_o5 1702 40 248 21518405 434387977 = (31506184, 1021676745) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 246 81 81 36 327 5 41 cML_o5 rIL_o5 1702 40 208 31506184 1021676745 = (38788544, 1735764805) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 246 81 81 36 327 5 41 cML_o5 rIL_o5 1702 40 168 38788544 1735764805 = (43347704, 2361172865) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 246 81 81 36 327 5 41 cML_o5 rIL_o5 1702 40 128 43347704 2361172865 = (45275894, 2698020204) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 246 81 81 36 327 5 41 cML_o5 rIL_o5 1702 40 88 45275894 2698020204 = (45513503, 2747615857) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 246 81 81 36 327 5 41 cML_o5 rIL_o5 1702 40 48 45513503 2747615857 = (45513503, 2747615857) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 246 81 81 36 327 5 41 cML_o5 rIL_o5 1702 40 8 45513503 2747615857 = (45513503, 2747615857) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 246 81 81 36 327 5 41 cML_o5 rIL_o5 1702 8 0 45513503 2747615857 = (45513503, 2747615857) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 246 81 81 36 327 5 = (45513503, 2747615857) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 81 + 327 = 40 + 368 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 368 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win6.lo win6.hi 1 (win6.ones 5) = true := by
  change rowCheck 1601 1800 1 ⟨182, 246, 81, 81, 36, 5, 516⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win6.o6: S=192, D=265, w=90, t=89, u=40, g=6, A=741
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1148, 1189, 1230, 1271, 1311, 1350, 1388, 1425, 1461, 1496, 1530, 1563, 1595, 1626, 1656, 1685, 1713, 1740, 1766, 1791, 1815, 1838, 1860, 1881, 1901, 1920, 1938, 1955, 1971, 1986, 2000, 2013, 2025, 2036, 2046, 2055, 2063, 2070, 2076, 2081, 2085, 2088]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053]
private theorem hMF_o6 : cFastB 90 89 40 355 89 90 = 2090 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2090 = 45 := by decide +kernel
private theorem hML_o6 : buildCMid 90 89 40 355 (nmin (265 + 1) 89) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2090 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 265 90 89 40 = (461935, 71223070, 26738505) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 192 90 89 40 80 186 0 = 1182908 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 192 90 89 40 80 106 1182908 = 9656760 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 192 90 89 40 80 26 9656760 = 24384053 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 192 90 89 40 26 0 24384053 = 24951620 := by decide +kernel
private theorem hTR_o6 : triRankFastB 192 265 90 89 40 = 24951620 := by
  apply triRankFastB_of_chunk
  rw [show 265 + 1 = 80 + 186 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 186 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 265 90 89 40 355 6 45 cML_o6 rIL_o6 2090 40 405 0 0 = (1436701, 14367491) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 265 90 89 40 355 6 45 cML_o6 rIL_o6 2090 40 365 1436701 14367491 = (10063491, 135006531) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 265 90 89 40 355 6 45 cML_o6 rIL_o6 2090 40 325 10063491 135006531 = (26208917, 511338918) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 265 90 89 40 355 6 45 cML_o6 rIL_o6 2090 40 285 26208917 511338918 = (40282617, 1242659815) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 265 90 89 40 355 6 45 cML_o6 rIL_o6 2090 40 245 40282617 1242659815 = (51101375, 2220307605) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 265 90 89 40 355 6 45 cML_o6 rIL_o6 2090 40 205 51101375 2220307605 = (58576135, 3190599985) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 265 90 89 40 355 6 45 cML_o6 rIL_o6 2090 40 165 58576135 3190599985 = (62717230, 3887986278) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 265 90 89 40 355 6 45 cML_o6 rIL_o6 2090 40 125 62717230 3887986278 = (63991730, 4149546550) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 265 90 89 40 355 6 45 cML_o6 rIL_o6 2090 40 85 63991730 4149546550 = (64040471, 4161254428) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 265 90 89 40 355 6 45 cML_o6 rIL_o6 2090 40 45 64040471 4161254428 = (64040471, 4161254428) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 265 90 89 40 355 6 45 cML_o6 rIL_o6 2090 40 5 64040471 4161254428 = (64040471, 4161254428) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 265 90 89 40 355 6 45 cML_o6 rIL_o6 2090 5 0 64040471 4161254428 = (64040471, 4161254428) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 265 90 89 40 355 6 = (64040471, 4161254428) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 90 + 355 = 40 + 405 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 405 = 40 + 365 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 365 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 325 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win6.lo win6.hi 1 (win6.ones 6) = true := by
  change rowCheck 1601 1800 1 ⟨192, 265, 90, 89, 40, 6, 741⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win6.o7: S=214, D=287, w=96, t=94, u=44, g=7, A=527
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1350, 1395, 1439, 1482, 1524, 1565, 1605, 1644, 1682, 1719, 1755, 1790, 1824, 1857, 1889, 1920, 1950, 1979, 2007, 2034, 2060, 2085, 2109, 2132, 2154, 2175, 2195, 2214, 2232, 2249, 2265, 2280, 2294, 2307, 2319, 2330, 2340, 2349, 2357, 2364, 2370, 2375, 2379]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366]
private theorem hMF_o7 : cFastB 96 94 44 383 94 96 = 2382 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2382 = 48 := by decide +kernel
private theorem hML_o7 : buildCMid 96 94 44 383 (nmin (287 + 1) 94) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2382 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 287 96 94 44 = (571822, 95286326, 35409145) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 214 96 94 44 80 208 0 = 1502589 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 214 96 94 44 80 128 1502589 = 11282842 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 214 96 94 44 80 48 11282842 = 32387550 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 214 96 94 44 48 0 32387550 = 35889375 := by decide +kernel
private theorem hTR_o7 : triRankFastB 214 287 96 94 44 = 35889375 := by
  apply triRankFastB_of_chunk
  rw [show 287 + 1 = 80 + 208 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 208 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 287 96 94 44 383 7 48 cML_o7 rIL_o7 2382 40 439 0 0 = (1561651, 17175261) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 287 96 94 44 383 7 48 cML_o7 rIL_o7 2382 40 399 1561651 17175261 = (11010591, 158612691) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 287 96 94 44 383 7 48 cML_o7 rIL_o7 2382 40 359 11010591 158612691 = (30574729, 599422586) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 287 96 94 44 383 7 48 cML_o7 rIL_o7 2382 40 319 30574729 599422586 = (48787891, 1480951606) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 287 96 94 44 383 7 48 cML_o7 rIL_o7 2382 40 279 48787891 1480951606 = (63375439, 2733905356) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 287 96 94 44 383 7 48 cML_o7 rIL_o7 2382 40 239 63375439 2733905356 = (74152719, 4086453676) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 287 96 94 44 383 7 48 cML_o7 rIL_o7 2382 40 199 74152719 4086453676 = (81118799, 5233821196) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 287 96 94 44 383 7 48 cML_o7 rIL_o7 2382 40 159 81118799 5233821196 = (84387303, 5896401745) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 287 96 94 44 383 7 48 cML_o7 rIL_o7 2382 40 119 84387303 5896401745 = (85026733, 6049033411) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 287 96 94 44 383 7 48 cML_o7 rIL_o7 2382 40 79 85026733 6049033411 = (85027382, 6049214690) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 287 96 94 44 383 7 48 cML_o7 rIL_o7 2382 40 39 85027382 6049214690 = (85027382, 6049214690) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 287 96 94 44 383 7 48 cML_o7 rIL_o7 2382 39 0 85027382 6049214690 = (85027382, 6049214690) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 287 96 94 44 383 7 = (85027382, 6049214690) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 96 + 383 = 40 + 439 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 439 = 40 + 399 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 399 = 40 + 359 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 359 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win6.lo win6.hi 1 (win6.ones 7) = true := by
  change rowCheck 1601 1800 1 ⟨214, 287, 96, 94, 44, 7, 527⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win6.o8: S=177, D=238, w=73, t=71, u=34, g=8, A=4035
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 839, 872, 904, 935, 965, 994, 1022, 1049, 1075, 1100, 1124, 1147, 1169, 1190, 1210, 1229, 1247, 1264, 1280, 1295, 1309, 1322, 1334, 1345, 1355, 1364, 1372, 1379, 1385, 1390, 1394]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374]
private theorem hMF_o8 : cFastB 73 71 34 311 71 73 = 1397 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1397 = 37 := by decide +kernel
private theorem hML_o8 : buildCMid 73 71 34 311 (nmin (238 + 1) 71) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1397 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 238 73 71 34 = (283000, 38668117, 13355717) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 177 73 71 34 80 159 0 = 915169 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 177 73 71 34 80 79 915169 = 7591769 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 177 73 71 34 79 0 7591769 = 14879532 := by decide +kernel
private theorem hTR_o8 : triRankFastB 177 238 73 71 34 = 14879532 := by
  apply triRankFastB_of_chunk
  rw [show 238 + 1 = 80 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 159 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 238 73 71 34 311 8 37 cML_o8 rIL_o8 1397 40 344 0 0 = (1264151, 15174962) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 238 73 71 34 311 8 37 cML_o8 rIL_o8 1397 40 304 1264151 15174962 = (8594294, 134975437) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 238 73 71 34 311 8 37 cML_o8 rIL_o8 1397 40 264 8594294 134975437 = (17861049, 470937911) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 238 73 71 34 311 8 37 cML_o8 rIL_o8 1397 40 224 17861049 470937911 = (24993416, 997771724) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 238 73 71 34 311 8 37 cML_o8 rIL_o8 1397 40 184 24993416 997771724 = (29890596, 1552986464) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 238 73 71 34 311 8 37 cML_o8 rIL_o8 1397 40 144 29890596 1552986464 = (32553201, 1957876475) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 238 73 71 34 311 8 37 cML_o8 rIL_o8 1397 40 104 32553201 1957876475 = (33246571, 2088210124) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 238 73 71 34 311 8 37 cML_o8 rIL_o8 1397 40 64 33246571 2088210124 = (33253976, 2089861847) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 238 73 71 34 311 8 37 cML_o8 rIL_o8 1397 40 24 33253976 2089861847 = (33253976, 2089861847) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 238 73 71 34 311 8 37 cML_o8 rIL_o8 1397 24 0 33253976 2089861847 = (33253976, 2089861847) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 238 73 71 34 311 8 = (33253976, 2089861847) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 73 + 311 = 40 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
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
  change rowCheck 1601 1800 1 ⟨177, 238, 73, 71, 34, 8, 4035⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win6.o9: S=125, D=170, w=54, t=54, u=25, g=1, A=794
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753]
private theorem hMF_o9 : cFastB 54 54 25 224 54 54 = 780 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem hML_o9 : buildCMid 54 54 25 224 (nmin (170 + 1) 54) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 780 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 170 54 54 25 = (112320, 11012365, 3913130) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 125 54 54 25 80 91 0 = 715360 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 125 54 54 25 80 11 715360 = 4055516 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 125 54 54 25 11 0 4055516 = 4089121 := by decide +kernel
private theorem hTR_o9 : triRankFastB 125 170 54 54 25 = 4089121 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 170 54 54 25 224 1 27 cML_o9 rIL_o9 780 40 238 0 0 = (901201, 4520976) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 170 54 54 25 224 1 27 cML_o9 rIL_o9 780 40 198 901201 4520976 = (4698202, 50128217) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 170 54 54 25 224 1 27 cML_o9 rIL_o9 780 40 158 4698202 50128217 = (7915981, 177259265) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 170 54 54 25 224 1 27 cML_o9 rIL_o9 780 40 118 7915981 177259265 = (9895621, 331958225) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 170 54 54 25 224 1 27 cML_o9 rIL_o9 780 40 78 9895621 331958225 = (10653516, 419006524) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 170 54 54 25 224 1 27 cML_o9 rIL_o9 780 40 38 10653516 419006524 = (10698033, 425512392) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 170 54 54 25 224 1 27 cML_o9 rIL_o9 780 38 0 10698033 425512392 = (10698033, 425512392) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 170 54 54 25 224 1 = (10698033, 425512392) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 54 + 224 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  exact hPK_o9_6
private theorem row_o9_ok : rowCheck win6.lo win6.hi 1 (win6.ones 9) = true := by
  change rowCheck 1601 1800 1 ⟨125, 170, 54, 54, 25, 1, 794⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win6.h0: S=55, D=75, w=23, t=23, u=11, g=1, A=84
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 101, 111, 120, 128, 135, 141, 146, 150, 153, 155]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153]
private theorem hMF_h0 : cFastB 23 23 11 98 23 23 = 156 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 156 = 12 := by decide +kernel
private theorem hML_h0 : buildCMid 23 23 11 98 (nmin (75 + 1) 23) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 156 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 75 23 23 11 = (10062, 433160, 148564) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 55 23 23 11 76 0 0 = 163094 := by decide +kernel
private theorem hTR_h0 : triRankFastB 55 75 23 23 11 = 163094 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 75 23 23 11 98 1 12 cML_h0 rIL_h0 156 40 81 0 0 = (224471, 1633498) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 75 23 23 11 98 1 12 cML_h0 rIL_h0 156 40 41 224471 1633498 = (399926, 7170121) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 75 23 23 11 98 1 12 cML_h0 rIL_h0 156 40 1 399926 7170121 = (407458, 7624771) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 75 23 23 11 98 1 12 cML_h0 rIL_h0 156 1 0 407458 7624771 = (407458, 7624771) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 75 23 23 11 98 1 = (407458, 7624771) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 23 + 98 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win6.lo win6.hi 2 (win6.h0) = true := by
  change rowCheck 1601 1800 2 ⟨55, 75, 23, 23, 11, 1, 84⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win6.h1: S=124, D=169, w=54, t=54, u=25, g=18, A=170
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747]
private theorem hMF_h1 : cFastB 54 54 25 223 54 54 = 780 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem hML_h1 : buildCMid 54 54 25 223 (nmin (169 + 1) 54) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 18 780 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 169 54 54 25 = (111540, 10879765, 3885245) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 124 54 54 25 80 90 0 = 715360 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 124 54 54 25 80 10 715360 = 3986886 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 124 54 54 25 10 0 3986886 = 4012681 := by decide +kernel
private theorem hTR_h1 : triRankFastB 124 169 54 54 25 = 4012681 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 169 54 54 25 223 18 27 cML_h1 rIL_h1 780 40 237 0 0 = (794101, 17488091) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 169 54 54 25 223 18 27 cML_h1 rIL_h1 780 40 197 794101 17488091 = (3960409, 120942686) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 169 54 54 25 223 18 27 cML_h1 rIL_h1 780 40 157 3960409 120942686 = (6244489, 277159246) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 169 54 54 25 223 18 27 cML_h1 rIL_h1 780 40 117 6244489 277159246 = (7280979, 387765318) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 169 54 54 25 223 18 27 cML_h1 rIL_h1 780 40 77 7280979 387765318 = (7375510, 400972475) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 169 54 54 25 223 18 27 cML_h1 rIL_h1 780 40 37 7375510 400972475 = (7375510, 400972475) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 169 54 54 25 223 18 27 cML_h1 rIL_h1 780 37 0 7375510 400972475 = (7375510, 400972475) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 169 54 54 25 223 18 = (7375510, 400972475) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 54 + 223 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win6.lo win6.hi 2 (win6.h1) = true := by
  change rowCheck 1601 1800 2 ⟨124, 169, 54, 54, 25, 18, 170⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win6_ok : windowCheck win6 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
