import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

def win8 : WindowCert :=
  { lo := 3201, hi := 3300
    ones := ![
    ⟨98, 133, 42, 41, 18, 0, 85245⟩,
    ⟨111, 151, 47, 46, 21, 1, 48362⟩,
    ⟨125, 170, 54, 52, 24, 2, 7584⟩,
    ⟨142, 193, 61, 60, 27, 3, 2859⟩,
    ⟨158, 215, 70, 70, 33, 4, 1841⟩,
    ⟨173, 235, 75, 73, 34, 5, 2009⟩,
    ⟨168, 228, 73, 72, 32, 6, 21250⟩,
    ⟨175, 238, 77, 77, 35, 7, 119302⟩,
    ⟨230, 313, 100, 99, 43, 12, 43350⟩
    ]
    h0 := ⟨33, 45, 13, 13, 5, 1, 79⟩
    h1 := ⟨109, 148, 47, 47, 20, 14, 149⟩ }

-- Window 8, o0
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 322, 339, 355, 370, 384, 397, 409, 420, 430, 439, 447, 454, 460, 465, 469, 472]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462]
private theorem hMF_o0 : cFastB 42 41 18 175 41 42 = 474 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 474 = 21 := by decide +kernel
private theorem hML_o0 : buildCMid 42 41 18 175 (nmin (133 + 1) 41) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 474 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 133 42 41 18 = (53583, 4105450, 1438616) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 98 42 41 18 80 54 0 = 564302 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 98 42 41 18 54 0 564302 = 1539346 := by decide +kernel
private theorem hTR_o0 : triRankFastB 98 133 42 41 18 = 1539346 := by
  apply triRankFastB_of_chunk
  rw [show 133 + 1 = 80 + 54 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 133 42 41 18 175 0 21 cML_o0 rIL_o0 474 40 177 0 0 = (686657, 2768731) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 133 42 41 18 175 0 21 cML_o0 rIL_o0 474 40 137 686657 2768731 = (2522558, 30961701) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 133 42 41 18 175 0 21 cML_o0 rIL_o0 474 40 97 2522558 30961701 = (3679913, 88390227) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 133 42 41 18 175 0 21 cML_o0 rIL_o0 474 40 57 3679913 88390227 = (4091613, 123731411) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 133 42 41 18 175 0 21 cML_o0 rIL_o0 474 40 17 4091613 123731411 = (4104029, 125173759) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 133 42 41 18 175 0 21 cML_o0 rIL_o0 474 17 0 4104029 125173759 = (4104029, 125173759) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 133 42 41 18 175 0 = (4104029, 125173759) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 42 + 175 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win8.lo win8.hi 1 (win8.ones 0) = true := by
  change rowCheck 3201 3300 1 ⟨98, 133, 42, 41, 18, 0, 85245⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Window 8, o1
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573]
private theorem hMF_o1 : cFastB 47 46 21 198 46 47 = 593 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 593 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 47 46 21 198 (nmin (151 + 1) 46) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 593 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 151 47 46 21 = (76224, 6619338, 2302733) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 111 47 46 21 80 72 0 = 610021 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 111 47 46 21 72 0 610021 = 2475372 := by decide +kernel
private theorem hTR_o1 : triRankFastB 111 151 47 46 21 = 2475372 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 151 47 46 21 198 1 24 cML_o1 rIL_o1 593 40 205 0 0 = (788151, 3958785) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 151 47 46 21 198 1 24 cML_o1 rIL_o1 593 40 165 788151 3958785 = (3422109, 42183126) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 151 47 46 21 198 1 24 cML_o1 rIL_o1 593 40 125 3422109 42183126 = (5312463, 131039758) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 151 47 46 21 198 1 24 cML_o1 rIL_o1 593 40 85 5312463 131039758 = (6254858, 211259962) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 151 47 46 21 198 1 24 cML_o1 rIL_o1 593 40 45 6254858 211259962 = (6407657, 229225218) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 151 47 46 21 198 1 24 cML_o1 rIL_o1 593 40 5 6407657 229225218 = (6407657, 229225218) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 151 47 46 21 198 1 24 cML_o1 rIL_o1 593 5 0 6407657 229225218 = (6407657, 229225218) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 151 47 46 21 198 1 = (6407657, 229225218) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 47 + 198 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win8.lo win8.hi 1 (win8.ones 1) = true := by
  change rowCheck 3201 3300 1 ⟨111, 151, 47, 46, 21, 1, 48362⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Window 8, o2
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 499, 522, 544, 565, 585, 604, 622, 639, 655, 670, 684, 697, 709, 720, 730, 739, 747, 754, 760, 765, 769]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747]
private theorem hMF_o2 : cFastB 54 52 24 224 52 54 = 772 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 772 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 54 52 24 224 (nmin (170 + 1) 52) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 772 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 170 54 52 24 = (111247, 10902032, 3856756) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 125 54 52 24 80 91 0 = 706752 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 125 54 52 24 80 11 706752 = 4019596 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 125 54 52 24 11 0 4019596 = 4053201 := by decide +kernel
private theorem hTR_o2 : triRankFastB 125 170 54 52 24 = 4053201 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 170 54 52 24 224 2 27 cML_o2 rIL_o2 772 40 238 0 0 = (895251, 5386638) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 170 54 52 24 224 2 27 cML_o2 rIL_o2 772 40 198 895251 5386638 = (4623827, 55474381) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 170 54 52 24 224 2 27 cML_o2 rIL_o2 772 40 158 4623827 55474381 = (7726147, 186486785) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 170 54 52 24 224 2 27 cML_o2 rIL_o2 772 40 118 7726147 186486785 = (9599187, 338165885) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 170 54 52 24 224 2 27 cML_o2 rIL_o2 772 40 78 9599187 338165885 = (10271098, 417045223) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 170 54 52 24 224 2 27 cML_o2 rIL_o2 772 40 38 10271098 417045223 = (10299820, 421318292) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 170 54 52 24 224 2 27 cML_o2 rIL_o2 772 38 0 10299820 421318292 = (10299820, 421318292) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 170 54 52 24 224 2 = (10299820, 421318292) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 54 + 224 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win8.lo win8.hi 1 (win8.ones 2) = true := by
  change rowCheck 3201 3300 1 ⟨125, 170, 54, 52, 24, 2, 7584⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Window 8, o3
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 629, 655, 680, 704, 727, 749, 770, 790, 809, 827, 844, 860, 875, 889, 902, 914, 925, 935, 944, 952, 959, 965, 970, 974, 977]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974]
private theorem hMF_o3 : cFastB 61 60 27 254 60 61 = 979 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 979 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 61 60 27 254 (nmin (193 + 1) 60) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 979 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 193 61 60 27 = (160097, 17806859, 6280673) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 142 61 60 27 80 114 0 = 781288 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 142 61 60 27 80 34 781288 = 5797436 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 142 61 60 27 34 0 5797436 = 6628427 := by decide +kernel
private theorem hTR_o3 : triRankFastB 142 193 61 60 27 = 6628427 := by
  apply triRankFastB_of_chunk
  rw [show 193 + 1 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 193 61 60 27 254 3 31 cML_o3 rIL_o3 979 40 275 0 0 = (1026151, 7194647) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 193 61 60 27 254 3 31 cML_o3 rIL_o3 979 40 235 1026151 7194647 = (6062619, 72123943) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 193 61 60 27 254 3 31 cML_o3 rIL_o3 979 40 195 6062619 72123943 = (10957095, 256002202) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 193 61 60 27 254 3 31 cML_o3 rIL_o3 979 40 155 10957095 256002202 = (14316035, 511287202) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 193 61 60 27 254 3 31 cML_o3 rIL_o3 979 40 115 14316035 511287202 = (16109130, 716552756) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 193 61 60 27 254 3 31 cML_o3 rIL_o3 979 40 75 16109130 716552756 = (16530760, 779458880) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 193 61 60 27 254 3 31 cML_o3 rIL_o3 979 40 35 16530760 779458880 = (16531939, 779675961) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 193 61 60 27 254 3 31 cML_o3 rIL_o3 979 35 0 16531939 779675961 = (16531939, 779675961) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 193 61 60 27 254 3 = (16531939, 779675961) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 61 + 254 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win8.lo win8.hi 1 (win8.ones 3) = true := by
  change rowCheck 3201 3300 1 ⟨142, 193, 61, 60, 27, 3, 2859⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Window 8, o4
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 764, 796, 827, 857, 886, 914, 941, 967, 992, 1016, 1039, 1061, 1082, 1102, 1121, 1139, 1156, 1172, 1187, 1201, 1214, 1226, 1237, 1247, 1256, 1264, 1271, 1277, 1282, 1286, 1289, 1291]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266]
private theorem hMF_o4 : cFastB 70 70 33 285 70 70 = 1292 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1292 = 35 := by decide +kernel
private theorem hML_o4 : buildCMid 70 70 33 285 (nmin (215 + 1) 70) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1292 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 215 70 70 33 = (233852, 29091641, 10579015) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 158 70 70 33 80 136 0 = 940595 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 158 70 70 33 80 56 940595 = 7427862 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 158 70 70 33 56 0 7427862 = 10688937 := by decide +kernel
private theorem hTR_o4 : triRankFastB 158 215 70 70 33 = 10688937 := by
  apply triRankFastB_of_chunk
  rw [show 215 + 1 = 80 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 136 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 215 70 70 33 285 4 35 cML_o4 rIL_o4 1292 40 315 0 0 = (1151101, 9217017) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 215 70 70 33 285 4 35 cML_o4 rIL_o4 1292 40 275 1151101 9217017 = (7619556, 90239707) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 215 70 70 33 285 4 35 cML_o4 rIL_o4 1292 40 235 7619556 90239707 = (15312949, 333189199) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 215 70 70 33 285 4 35 cML_o4 rIL_o4 1292 40 195 15312949 333189199 = (21071766, 725811140) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 215 70 70 33 285 4 35 cML_o4 rIL_o4 1292 40 155 21071766 725811140 = (24763686, 1122281620) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 215 70 70 33 285 4 35 cML_o4 rIL_o4 1292 40 115 24763686 1122281620 = (26417661, 1362134596) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 215 70 70 33 285 4 35 cML_o4 rIL_o4 1292 40 75 26417661 1362134596 = (26641007, 1401974906) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 215 70 70 33 285 4 35 cML_o4 rIL_o4 1292 40 35 26641007 1401974906 = (26641007, 1401974906) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 215 70 70 33 285 4 35 cML_o4 rIL_o4 1292 35 0 26641007 1401974906 = (26641007, 1401974906) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 215 70 70 33 285 4 = (26641007, 1401974906) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 70 + 285 = 40 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 315 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win8.lo win8.hi 1 (win8.ones 4) = true := by
  change rowCheck 3201 3300 1 ⟨158, 215, 70, 70, 33, 4, 1841⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Window 8, o5
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 909, 942, 974, 1005, 1035, 1064, 1092, 1119, 1145, 1170, 1194, 1217, 1239, 1260, 1280, 1299, 1317, 1334, 1350, 1365, 1379, 1392, 1404, 1415, 1425, 1434, 1442, 1449, 1455, 1460, 1464]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437]
private theorem hMF_o5 : cFastB 75 73 34 310 73 75 = 1467 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1467 = 38 := by decide +kernel
private theorem hML_o5 : buildCMid 75 73 34 310 (nmin (235 + 1) 73) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1467 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 235 75 73 34 = (291310, 39499102, 14083417) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 173 75 73 34 80 156 0 = 956835 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 173 75 73 34 80 76 956835 = 7874589 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 173 75 73 34 76 0 7874589 = 14664517 := by decide +kernel
private theorem hTR_o5 : triRankFastB 173 235 75 73 34 = 14664517 := by
  apply triRankFastB_of_chunk
  rw [show 235 + 1 = 80 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 156 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 235 75 73 34 310 5 38 cML_o5 rIL_o5 1467 40 345 0 0 = (1264151, 11382509) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 235 75 73 34 310 5 38 cML_o5 rIL_o5 1467 40 305 1264151 11382509 = (8666694, 108802358) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 235 75 73 34 310 5 38 cML_o5 rIL_o5 1467 40 265 8666694 108802358 = (18548305, 403592030) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 235 75 73 34 310 5 38 cML_o5 rIL_o5 1467 40 225 18548305 403592030 = (26301425, 909859072) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 235 75 73 34 310 5 38 cML_o5 rIL_o5 1467 40 185 26301425 909859072 = (31709485, 1476306652) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 235 75 73 34 310 5 38 cML_o5 rIL_o5 1467 40 145 31709485 1476306652 = (34770955, 1915516276) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 235 75 73 34 310 5 38 cML_o5 rIL_o5 1467 40 105 34770955 1915516276 = (35711445, 2084585997) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 235 75 73 34 310 5 38 cML_o5 rIL_o5 1467 40 65 35711445 2084585997 = (35740329, 2090753350) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 235 75 73 34 310 5 38 cML_o5 rIL_o5 1467 40 25 35740329 2090753350 = (35740329, 2090753350) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 235 75 73 34 310 5 38 cML_o5 rIL_o5 1467 25 0 35740329 2090753350 = (35740329, 2090753350) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 235 75 73 34 310 5 = (35740329, 2090753350) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 75 + 310 = 40 + 345 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 345 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win8.lo win8.hi 1 (win8.ones 5) = true := by
  change rowCheck 3201 3300 1 ⟨173, 235, 75, 73, 34, 5, 2009⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Window 8, o6
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 890, 921, 951, 980, 1008, 1035, 1061, 1086, 1110, 1133, 1155, 1176, 1196, 1215, 1233, 1250, 1266, 1281, 1295, 1308, 1320, 1331, 1341, 1350, 1358, 1365, 1371, 1376, 1380, 1383]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381]
private theorem hMF_o6 : cFastB 73 72 32 301 72 73 = 1385 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1385 = 37 := by decide +kernel
private theorem hML_o6 : buildCMid 73 72 32 301 (nmin (228 + 1) 72) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1385 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 228 73 72 32 = (266649, 35096838, 12514664) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 168 73 72 32 80 149 0 = 943633 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 168 73 72 32 80 69 943633 = 7663394 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 168 73 72 32 69 0 7663394 = 13043963 := by decide +kernel
private theorem hTR_o6 : triRankFastB 168 228 73 72 32 = 13043963 := by
  apply triRankFastB_of_chunk
  rw [show 228 + 1 = 80 + 149 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 149 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 228 73 72 32 301 6 37 cML_o6 rIL_o6 1385 40 334 0 0 = (1216551, 12171948) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 228 73 72 32 301 6 37 cML_o6 rIL_o6 1385 40 294 1216551 12171948 = (8217467, 112682168) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 228 73 72 32 301 6 37 cML_o6 rIL_o6 1385 40 254 8217467 112682168 = (17024846, 404185909) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 228 73 72 32 301 6 37 cML_o6 rIL_o6 1385 40 214 17024846 404185909 = (23758826, 874118131) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 228 73 72 32 301 6 37 cML_o6 rIL_o6 1385 40 174 23758826 874118131 = (28277126, 1367481411) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 228 73 72 32 301 6 37 cML_o6 rIL_o6 1385 40 134 28277126 1367481411 = (30585272, 1708021949) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 228 73 72 32 301 6 37 cML_o6 rIL_o6 1385 40 94 30585272 1708021949 = (31080182, 1798424146) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 228 73 72 32 301 6 37 cML_o6 rIL_o6 1385 40 54 31080182 1798424146 = (31080991, 1798602074) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 228 73 72 32 301 6 37 cML_o6 rIL_o6 1385 40 14 31080991 1798602074 = (31080991, 1798602074) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 228 73 72 32 301 6 37 cML_o6 rIL_o6 1385 14 0 31080991 1798602074 = (31080991, 1798602074) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 228 73 72 32 301 6 = (31080991, 1798602074) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 73 + 301 = 40 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 334 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win8.lo win8.hi 1 (win8.ones 6) = true := by
  change rowCheck 3201 3300 1 ⟨168, 228, 73, 72, 32, 6, 21250⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Window 8, o7
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 953, 987, 1020, 1052, 1083, 1113, 1142, 1170, 1197, 1223, 1248, 1272, 1295, 1317, 1338, 1358, 1377, 1395, 1412, 1428, 1443, 1457, 1470, 1482, 1493, 1503, 1512, 1520, 1527, 1533, 1538, 1542, 1545, 1547]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516]
private theorem hMF_o7 : cFastB 77 77 35 315 77 77 = 1548 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1548 = 39 := by decide +kernel
private theorem hML_o7 : buildCMid 77 77 35 315 (nmin (238 + 1) 77) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1548 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 238 77 77 35 = (310374, 42706482, 15417612) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 175 77 77 35 80 159 0 = 1008493 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 175 77 77 35 80 79 1008493 = 8211852 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 175 77 77 35 79 0 8211852 = 15734100 := by decide +kernel
private theorem hTR_o7 : triRankFastB 175 238 77 77 35 = 15734100 := by
  apply triRankFastB_of_chunk
  rw [show 238 + 1 = 80 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 159 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 238 77 77 35 315 7 39 cML_o7 rIL_o7 1548 40 352 0 0 = (1270101, 13976100) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 238 77 77 35 315 7 39 cML_o7 rIL_o7 1548 40 312 1270101 13976100 = (8767419, 126988281) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 238 77 77 35 315 7 39 cML_o7 rIL_o7 1548 40 272 8767419 126988281 = (19208320, 456558000) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 238 77 77 35 315 7 39 cML_o7 rIL_o7 1548 40 232 19208320 456558000 = (27386849, 1007313793) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 238 77 77 35 315 7 39 cML_o7 rIL_o7 1548 40 192 27386849 1007313793 = (33090609, 1616604073) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 238 77 77 35 315 7 39 cML_o7 rIL_o7 1548 40 152 33090609 1616604073 = (36317979, 2086593507) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 238 77 77 35 315 7 39 cML_o7 rIL_o7 1548 40 112 36317979 2086593507 = (37304619, 2266297702) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 238 77 77 35 315 7 39 cML_o7 rIL_o7 1548 40 72 37304619 2266297702 = (37334827, 2272829796) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 238 77 77 35 315 7 39 cML_o7 rIL_o7 1548 40 32 37334827 2272829796 = (37334827, 2272829796) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 238 77 77 35 315 7 39 cML_o7 rIL_o7 1548 32 0 37334827 2272829796 = (37334827, 2272829796) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 238 77 77 35 315 7 = (37334827, 2272829796) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 77 + 315 = 40 + 352 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 352 = 40 + 312 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 312 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win8.lo win8.hi 1 (win8.ones 7) = true := by
  change rowCheck 3201 3300 1 ⟨175, 238, 77, 77, 35, 7, 119302⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Window 8, o8
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1342, 1386, 1430, 1474, 1518, 1562, 1606, 1649, 1691, 1732, 1772, 1811, 1849, 1886, 1922, 1957, 1991, 2024, 2056, 2087, 2117, 2146, 2174, 2201, 2227, 2252, 2276, 2299, 2321, 2342, 2362, 2381, 2399, 2416, 2432, 2447, 2461, 2474, 2486, 2497, 2507, 2516, 2524, 2531, 2537, 2542, 2546, 2549]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956, 991, 1026, 1062, 1098, 1135, 1172, 1210, 1248, 1287, 1326, 1366, 1406, 1447, 1488, 1530, 1572, 1615, 1658, 1702, 1746, 1791, 1836, 1882, 1928, 1975, 2022, 2070, 2118, 2167, 2216, 2266, 2316, 2367, 2418, 2470, 2522]
private theorem hMF_o8 : cFastB 100 99 43 413 99 100 = 2551 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2551 = 50 := by decide +kernel
private theorem hML_o8 : buildCMid 100 99 43 413 (nmin (313 + 1) 99) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 12 2551 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 313 100 99 43 = (673514, 121674087, 43277284) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 230 100 99 43 80 234 0 = 1209989 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 230 100 99 43 80 154 1209989 = 10218524 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 230 100 99 43 80 74 10218524 = 33512808 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 230 100 99 43 74 0 33512808 = 44887031 := by decide +kernel
private theorem hTR_o8 : triRankFastB 230 313 100 99 43 = 44887031 := by
  apply triRankFastB_of_chunk
  rw [show 313 + 1 = 80 + 234 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 234 = 80 + 154 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 154 = 80 + 74 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 313 100 99 43 413 12 50 cML_o8 rIL_o8 2551 40 473 0 0 = (1686601, 26979335) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 313 100 99 43 413 12 50 cML_o8 rIL_o8 2551 40 433 1686601 26979335 = (11957691, 231943815) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 313 100 99 43 413 12 50 cML_o8 rIL_o8 2551 40 393 11957691 231943815 = (34165269, 837964719) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 313 100 99 43 413 12 50 cML_o8 rIL_o8 2551 40 353 34165269 837964719 = (55541529, 1996249909) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 313 100 99 43 413 12 50 cML_o8 rIL_o8 2551 40 313 55541529 1996249909 = (72981367, 3607272615) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 313 100 99 43 413 12 50 cML_o8 rIL_o8 2551 40 273 72981367 3607272615 = (86339787, 5372584355) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 313 100 99 43 413 12 50 cML_o8 rIL_o8 2551 40 233 86339787 5372584355 = (95616607, 6965683295) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 313 100 99 43 413 12 50 cML_o8 rIL_o8 2551 40 193 95616607 6965683295 = (100819902, 8061897716) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 313 100 99 43 413 12 50 cML_o8 rIL_o8 2551 40 153 100819902 8061897716 = (102488202, 8476333936) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 313 100 99 43 413 12 50 cML_o8 rIL_o8 2551 40 113 102488202 8476333936 = (102571681, 8500072241) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 313 100 99 43 413 12 50 cML_o8 rIL_o8 2551 40 73 102571681 8500072241 = (102571681, 8500072241) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 313 100 99 43 413 12 50 cML_o8 rIL_o8 2551 40 33 102571681 8500072241 = (102571681, 8500072241) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 313 100 99 43 413 12 50 cML_o8 rIL_o8 2551 33 0 102571681 8500072241 = (102571681, 8500072241) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 313 100 99 43 413 12 = (102571681, 8500072241) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 100 + 413 = 40 + 473 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 473 = 40 + 433 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 433 = 40 + 393 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 393 = 40 + 353 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 353 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win8.lo win8.hi 1 (win8.ones 8) = true := by
  change rowCheck 3201 3300 1 ⟨230, 313, 100, 99, 43, 12, 43350⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Window 8, h0
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem hMF_h0 : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 54 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 33 13 13 5 46 0 0 = 21180 := by decide +kernel
private theorem hTR_h0 : triRankFastB 33 45 13 13 5 = 21180 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 45 13 13 5 58 1 7 cML_h0 rIL_h0 54 40 31 0 0 = (45878, 477841) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 45 13 13 5 58 1 7 cML_h0 rIL_h0 54 31 0 45878 477841 = (49719, 601944) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 45 13 13 5 58 1 = (49719, 601944) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win8.lo win8.hi 2 (win8.h0) = true := by
  change rowCheck 3201 3300 2 ⟨33, 45, 13, 13, 5, 1, 79⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Window 8, h1
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585]
private theorem hMF_h1 : cFastB 47 47 20 195 47 47 = 588 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 588 = 24 := by decide +kernel
private theorem hML_h1 : buildCMid 47 47 20 195 (nmin (148 + 1) 47) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 14 588 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 148 47 47 20 = (73794, 6297872, 2218902) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 109 47 47 20 80 69 0 = 628793 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 109 47 47 20 69 0 628793 = 2351013 := by decide +kernel
private theorem hTR_h1 : triRankFastB 109 148 47 47 20 = 2351013 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 148 47 47 20 195 14 24 cML_h1 rIL_h1 588 40 202 0 0 = (692951, 12493724) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 148 47 47 20 195 14 24 cML_h1 rIL_h1 588 40 162 692951 12493724 = (2819181, 80810378) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 148 47 47 20 195 14 24 cML_h1 rIL_h1 588 40 122 2819181 80810378 = (4079741, 168852578) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 148 47 47 20 195 14 24 cML_h1 rIL_h1 588 40 82 4079741 168852578 = (4427347, 205468350) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 148 47 47 20 195 14 24 cML_h1 rIL_h1 588 40 42 4427347 205468350 = (4427981, 205557496) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 148 47 47 20 195 14 24 cML_h1 rIL_h1 588 40 2 4427981 205557496 = (4427981, 205557496) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 148 47 47 20 195 14 24 cML_h1 rIL_h1 588 2 0 4427981 205557496 = (4427981, 205557496) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 148 47 47 20 195 14 = (4427981, 205557496) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 47 + 195 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win8.lo win8.hi 2 (win8.h1) = true := by
  change rowCheck 3201 3300 2 ⟨109, 148, 47, 47, 20, 14, 149⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win8_ok : windowCheck win8 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
