import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win3.o0: S=106, D=144, w=46, t=46, u=21, g=0, A=27911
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
private theorem row_o0_ok : rowCheck win3.lo win3.hi 1 (win3.ones 0) = true := by
  change rowCheck 1251 1400 1 ⟨106, 144, 46, 46, 21, 0, 27911⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win3.o1: S=113, D=154, w=48, t=48, u=23, g=1, A=57727
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 371, 393, 414, 434, 453, 471, 488, 504, 519, 533, 546, 558, 569, 579, 588, 596, 603, 609, 614, 618, 621, 623]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622]
private theorem hMF_o1 : cFastB 48 48 23 202 48 48 = 624 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 624 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 48 48 23 202 (nmin (154 + 1) 48) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 624 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 154 48 48 23 = (81744, 7242716, 2535612) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 113 48 48 23 80 75 0 = 624287 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 113 48 48 23 75 0 624287 = 2693754 := by decide +kernel
private theorem hTR_o1 : triRankFastB 113 154 48 48 23 = 2693754 := by
  apply triRankFastB_of_chunk
  rw [show 154 + 1 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 154 48 48 23 202 1 24 cML_o1 rIL_o1 624 40 210 0 0 = (806001, 4047552) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 154 48 48 23 202 1 24 cML_o1 rIL_o1 624 40 170 806001 4047552 = (3630075, 43529841) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 154 48 48 23 202 1 24 cML_o1 rIL_o1 624 40 130 3630075 43529841 = (5714415, 138848425) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 154 48 48 23 202 1 24 cML_o1 rIL_o1 624 40 90 5714415 138848425 = (6801370, 230197930) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 154 48 48 23 202 1 24 cML_o1 rIL_o1 624 40 50 6801370 230197930 = (7016310, 255408533) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 154 48 48 23 202 1 24 cML_o1 rIL_o1 624 40 10 7016310 255408533 = (7016310, 255408533) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 154 48 48 23 202 1 24 cML_o1 rIL_o1 624 10 0 7016310 255408533 = (7016310, 255408533) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 154 48 48 23 202 1 = (7016310, 255408533) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 48 + 202 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win3.lo win3.hi 1 (win3.ones 1) = true := by
  change rowCheck 1251 1400 1 ⟨113, 154, 48, 48, 23, 1, 57727⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win3.o2: S=120, D=164, w=51, t=50, u=23, g=2, A=28437
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693]
private theorem hMF_o2 : cFastB 51 50 23 215 50 51 = 695 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 695 = 26 := by decide +kernel
private theorem hML_o2 : buildCMid 51 50 23 215 (nmin (164 + 1) 50) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 695 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 164 51 50 23 = (96978, 9146177, 3183670) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 120 51 50 23 80 85 0 = 639076 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 120 51 50 23 80 5 639076 = 3377639 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 120 51 50 23 5 0 3377639 = 3381734 := by decide +kernel
private theorem hTR_o2 : triRankFastB 120 164 51 50 23 = 3381734 := by
  apply triRankFastB_of_chunk
  rw [show 164 + 1 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 164 51 50 23 215 2 26 cML_o2 rIL_o2 695 40 226 0 0 = (859551, 5173404) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 164 51 50 23 215 2 26 cML_o2 rIL_o2 695 40 186 859551 5173404 = (4155734, 52615546) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 164 51 50 23 215 2 26 cML_o2 rIL_o2 695 40 146 4155734 52615546 = (6733283, 169283415) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 164 51 50 23 215 2 26 cML_o2 rIL_o2 695 40 106 6733283 169283415 = (8200823, 292487675) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 164 51 50 23 215 2 26 cML_o2 rIL_o2 695 40 66 8200823 292487675 = (8620639, 342521213) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 164 51 50 23 215 2 26 cML_o2 rIL_o2 695 40 26 8620639 342521213 = (8624909, 343167541) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 164 51 50 23 215 2 26 cML_o2 rIL_o2 695 26 0 8624909 343167541 = (8624909, 343167541) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 164 51 50 23 215 2 = (8624909, 343167541) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 51 + 215 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win3.lo win3.hi 1 (win3.ones 2) = true := by
  change rowCheck 1251 1400 1 ⟨120, 164, 51, 50, 23, 2, 28437⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win3.o3: S=134, D=186, w=60, t=60, u=29, g=3, A=2790
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 554, 582, 609, 635, 660, 684, 707, 729, 750, 770, 789, 807, 824, 840, 855, 869, 882, 894, 905, 915, 924, 932, 939, 945, 950, 954, 957, 959]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943]
private theorem hMF_o3 : cFastB 60 60 29 246 60 60 = 960 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 960 = 30 := by decide +kernel
private theorem hML_o3 : buildCMid 60 60 29 246 (nmin (186 + 1) 60) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 960 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 186 60 60 29 = (150720, 16200880, 5847565) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 134 60 60 29 80 107 0 = 727144 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 134 60 60 29 80 27 727144 = 5283927 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 134 60 60 29 27 0 5283927 = 5702310 := by decide +kernel
private theorem hTR_o3 : triRankFastB 134 186 60 60 29 = 5702310 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 186 60 60 29 246 3 30 cML_o3 rIL_o3 960 40 266 0 0 = (984501, 6904224) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 186 60 60 29 246 3 30 cML_o3 rIL_o3 960 40 226 984501 6904224 = (5745546, 68830949) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 186 60 60 29 246 3 30 cML_o3 rIL_o3 960 40 186 5745546 68830949 = (10265938, 241512386) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 186 60 60 29 246 3 30 cML_o3 rIL_o3 960 40 146 10265938 241512386 = (13275698, 472321786) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 186 60 60 29 246 3 30 cML_o3 rIL_o3 960 40 106 13275698 472321786 = (14753313, 641851254) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 186 60 60 29 246 3 30 cML_o3 rIL_o3 960 40 66 14753313 641851254 = (15005899, 679256955) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 186 60 60 29 246 3 30 cML_o3 rIL_o3 960 40 26 15005899 679256955 = (15005899, 679256955) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 186 60 60 29 246 3 30 cML_o3 rIL_o3 960 26 0 15005899 679256955 = (15005899, 679256955) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 186 60 60 29 246 3 = (15005899, 679256955) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 60 + 246 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win3.lo win3.hi 1 (win3.ones 3) = true := by
  change rowCheck 1251 1400 1 ⟨134, 186, 60, 60, 29, 3, 2790⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win3.o4: S=168, D=231, w=75, t=75, u=37, g=4, A=394
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 816, 852, 887, 921, 954, 986, 1017, 1047, 1076, 1104, 1131, 1157, 1182, 1206, 1229, 1251, 1272, 1292, 1311, 1329, 1346, 1362, 1377, 1391, 1404, 1416, 1427, 1437, 1446, 1454, 1461, 1467, 1472, 1476, 1479, 1481]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452]
private theorem hMF_o4 : cFastB 75 75 37 306 75 75 = 1482 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1482 = 38 := by decide +kernel
private theorem hML_o4 : buildCMid 75 75 37 306 (nmin (231 + 1) 75) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1482 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 231 75 75 37 = (288249, 38514463, 13998478) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 168 75 75 37 80 152 0 = 933243 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 168 75 75 37 80 72 933243 = 7813433 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 168 75 75 37 72 0 7813433 = 13813277 := by decide +kernel
private theorem hTR_o4 : triRankFastB 168 231 75 75 37 = 13813277 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 80 + 152 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 152 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 231 75 75 37 306 4 38 cML_o4 rIL_o4 1482 40 341 0 0 = (1246301, 9976041) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 231 75 75 37 306 4 38 cML_o4 rIL_o4 1482 40 301 1246301 9976041 = (8551853, 98534856) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 231 75 75 37 306 4 38 cML_o4 rIL_o4 1482 40 261 8551853 98534856 = (18408963, 373546984) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 231 75 75 37 306 4 38 cML_o4 rIL_o4 1482 40 221 18408963 373546984 = (26155634, 858624798) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 231 75 75 37 306 4 38 cML_o4 rIL_o4 1482 40 181 26155634 858624798 = (31535314, 1407229218) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 231 75 75 37 306 4 38 cML_o4 rIL_o4 1482 40 141 31535314 1407229218 = (34545369, 1830419686) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 231 75 75 37 306 4 38 cML_o4 rIL_o4 1482 40 101 34545369 1830419686 = (35443929, 1989189852) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 231 75 75 37 306 4 38 cML_o4 rIL_o4 1482 40 61 35443929 1989189852 = (35468025, 1994262629) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 231 75 75 37 306 4 38 cML_o4 rIL_o4 1482 40 21 35468025 1994262629 = (35468025, 1994262629) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 231 75 75 37 306 4 38 cML_o4 rIL_o4 1482 21 0 35468025 1994262629 = (35468025, 1994262629) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 231 75 75 37 306 4 = (35468025, 1994262629) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 75 + 306 = 40 + 341 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 341 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win3.lo win3.hi 1 (win3.ones 4) = true := by
  change rowCheck 1251 1400 1 ⟨168, 231, 75, 75, 37, 4, 394⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win3.o5: S=184, D=255, w=86, t=85, u=37, g=5, A=547
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1045, 1083, 1121, 1159, 1197, 1234, 1270, 1305, 1339, 1372, 1404, 1435, 1465, 1494, 1522, 1549, 1575, 1600, 1624, 1647, 1669, 1690, 1710, 1729, 1747, 1764, 1780, 1795, 1809, 1822, 1834, 1845, 1855, 1864, 1872, 1879, 1885, 1890, 1894, 1897]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761, 1804, 1847, 1891]
private theorem hMF_o5 : cFastB 86 85 37 341 85 86 = 1899 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1899 = 43 := by decide +kernel
private theorem hML_o5 : buildCMid 86 85 37 341 (nmin (255 + 1) 85) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1899 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 255 86 85 37 = (404530, 59959240, 22303673) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 184 86 85 37 80 176 0 = 1074410 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 184 86 85 37 80 96 1074410 = 8965200 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 184 86 85 37 80 16 8965200 = 20715876 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 184 86 85 37 16 0 20715876 = 20856840 := by decide +kernel
private theorem hTR_o5 : triRankFastB 184 255 86 85 37 = 20856840 := by
  apply triRankFastB_of_chunk
  rw [show 255 + 1 = 80 + 176 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 176 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 255 86 85 37 341 5 43 cML_o5 rIL_o5 1899 40 387 0 0 = (1383151, 12450289) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 255 86 85 37 341 5 43 cML_o5 rIL_o5 1899 40 347 1383151 12450289 = (9654771, 119949474) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 255 86 85 37 341 5 43 cML_o5 rIL_o5 1899 40 307 9654771 119949474 = (23905852, 458185363) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 255 86 85 37 341 5 43 cML_o5 rIL_o5 1899 40 267 23905852 458185363 = (35928679, 1106347145) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 255 86 85 37 341 5 43 cML_o5 rIL_o5 1899 40 227 35928679 1106347145 = (44965579, 1944100685) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 255 86 85 37 341 5 43 cML_o5 rIL_o5 1899 40 187 44965579 1944100685 = (50964079, 2736022225) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 255 86 85 37 341 5 43 cML_o5 rIL_o5 1899 40 147 50964079 2736022225 = (53959854, 3245878243) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 255 86 85 37 341 5 43 cML_o5 rIL_o5 1899 40 107 53959854 3245878243 = (54625784, 3383052449) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 255 86 85 37 341 5 43 cML_o5 rIL_o5 1899 40 67 54625784 3383052449 = (54628426, 3383696148) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 255 86 85 37 341 5 43 cML_o5 rIL_o5 1899 40 27 54628426 3383696148 = (54628426, 3383696148) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 255 86 85 37 341 5 43 cML_o5 rIL_o5 1899 27 0 54628426 3383696148 = (54628426, 3383696148) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 255 86 85 37 341 5 = (54628426, 3383696148) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 86 + 341 = 40 + 387 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 387 = 40 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 347 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win3.lo win3.hi 1 (win3.ones 5) = true := by
  change rowCheck 1251 1400 1 ⟨184, 255, 86, 85, 37, 5, 547⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win3.o6: S=186, D=250, w=75, t=74, u=37, g=6, A=739
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 816, 852, 887, 921, 954, 986, 1017, 1047, 1076, 1104, 1131, 1157, 1182, 1206, 1229, 1251, 1272, 1292, 1311, 1329, 1346, 1362, 1377, 1391, 1404, 1416, 1427, 1437, 1446, 1454, 1461, 1467, 1472, 1476, 1479]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458]
private theorem hMF_o6 : cFastB 75 74 37 325 74 75 = 1481 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1481 = 38 := by decide +kernel
private theorem hML_o6 : buildCMid 75 74 37 325 (nmin (250 + 1) 74) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1481 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 250 75 74 37 = (316231, 45271941, 15388485) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 186 75 74 37 80 171 0 = 896310 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 186 75 74 37 80 91 896310 = 7666254 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 186 75 74 37 80 11 7666254 = 17489348 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 186 75 74 37 11 0 17489348 = 17540399 := by decide +kernel
private theorem hTR_o6 : triRankFastB 186 250 75 74 37 = 17540399 := by
  apply triRankFastB_of_chunk
  rw [show 250 + 1 = 80 + 171 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 171 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 250 75 74 37 325 6 38 cML_o6 rIL_o6 1481 40 360 0 0 = (1347451, 13477406) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 250 75 74 37 325 6 38 cML_o6 rIL_o6 1481 40 320 1347451 13477406 = (9310206, 125958872) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 250 75 74 37 325 6 38 cML_o6 rIL_o6 1481 40 280 9310206 125958872 = (20085613, 463020048) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 250 75 74 37 325 6 38 cML_o6 rIL_o6 1481 40 240 20085613 463020048 = (28683912, 1042154079) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 250 75 74 37 325 6 38 cML_o6 rIL_o6 1481 40 200 28683912 1042154079 = (34914012, 1708325439) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 250 75 74 37 325 6 38 cML_o6 rIL_o6 1481 40 160 34914012 1708325439 = (38774512, 2272151199) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 250 75 74 37 325 6 38 cML_o6 rIL_o6 1481 40 120 38774512 2272151199 = (40338923, 2559031731) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 250 75 74 37 325 6 38 cML_o6 rIL_o6 1481 40 80 40338923 2559031731 = (40492603, 2592343075) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 250 75 74 37 325 6 38 cML_o6 rIL_o6 1481 40 40 40492603 2592343075 = (40492603, 2592343075) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 250 75 74 37 325 6 38 cML_o6 rIL_o6 1481 40 0 40492603 2592343075 = (40492603, 2592343075) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 250 75 74 37 325 6 = (40492603, 2592343075) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 75 + 325 = 40 + 360 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 360 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win3.lo win3.hi 1 (win3.ones 6) = true := by
  change rowCheck 1251 1400 1 ⟨186, 250, 75, 74, 37, 6, 739⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win3.o7: S=196, D=270, w=84, t=84, u=40, g=7, A=436
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1065, 1104, 1142, 1179, 1215, 1250, 1284, 1317, 1349, 1380, 1410, 1439, 1467, 1494, 1520, 1545, 1569, 1592, 1614, 1635, 1655, 1674, 1692, 1709, 1725, 1740, 1754, 1767, 1779, 1790, 1800, 1809, 1817, 1824, 1830, 1835, 1839, 1842, 1844]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808]
private theorem hMF_o7 : cFastB 84 84 40 354 84 84 = 1845 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1845 = 42 := by decide +kernel
private theorem hML_o7 : buildCMid 84 84 40 354 (nmin (270 + 1) 84) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1845 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 270 84 84 40 = (422505, 65626035, 22996900) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 196 84 84 40 80 191 0 = 893679 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 196 84 84 40 80 111 893679 = 8163484 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 196 84 84 40 80 31 8163484 = 22778213 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 196 84 84 40 31 0 22778213 = 23724829 := by decide +kernel
private theorem hTR_o7 : triRankFastB 196 270 84 84 40 = 23724829 := by
  apply triRankFastB_of_chunk
  rw [show 270 + 1 = 80 + 191 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 191 = 80 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 111 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 270 84 84 40 354 7 42 cML_o7 rIL_o7 1845 40 398 0 0 = (1460501, 16065348) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 270 84 84 40 354 7 42 cML_o7 rIL_o7 1845 40 358 1460501 16065348 = (10243891, 147649578) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 270 84 84 40 354 7 42 cML_o7 rIL_o7 1845 40 318 10243891 147649578 = (25070764, 548396995) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 270 84 84 40 354 7 42 cML_o7 rIL_o7 1845 40 278 25070764 548396995 = (37496515, 1291546203) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 270 84 84 40 354 7 42 cML_o7 rIL_o7 1845 40 238 37496515 1291546203 = (46991855, 2233059563) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 270 84 84 40 354 7 42 cML_o7 rIL_o7 1845 40 198 46991855 2233059563 = (53535195, 3140112123) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 270 84 84 40 354 7 42 cML_o7 rIL_o7 1845 40 158 53535195 3140112123 = (57131425, 3777517515) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 270 84 84 40 354 7 42 cML_o7 rIL_o7 1845 40 118 57131425 3777517515 = (58175725, 4000732050) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 270 84 84 40 354 7 42 cML_o7 rIL_o7 1845 40 78 58175725 4000732050 = (58203461, 4007628480) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 270 84 84 40 354 7 42 cML_o7 rIL_o7 1845 40 38 58203461 4007628480 = (58203461, 4007628480) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 270 84 84 40 354 7 42 cML_o7 rIL_o7 1845 38 0 58203461 4007628480 = (58203461, 4007628480) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 270 84 84 40 354 7 = (58203461, 4007628480) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 84 + 354 = 40 + 398 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 398 = 40 + 358 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 358 = 40 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 318 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win3.lo win3.hi 1 (win3.ones 7) = true := by
  change rowCheck 1251 1400 1 ⟨196, 270, 84, 84, 40, 7, 436⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win3.o8: S=148, D=201, w=64, t=64, u=28, g=8, A=16397
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 695, 722, 748, 773, 797, 820, 842, 863, 883, 902, 920, 937, 953, 968, 982, 995, 1007, 1018, 1028, 1037, 1045, 1052, 1058, 1063, 1067, 1070, 1072]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048]
private theorem hMF_o8 : cFastB 64 64 28 265 64 64 = 1073 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1073 = 32 := by decide +kernel
private theorem hML_o8 : buildCMid 64 64 28 265 (nmin (201 + 1) 64) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1073 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 201 64 64 28 = (182410, 21152049, 7503228) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 148 64 64 28 80 122 0 = 828962 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 148 64 64 28 80 42 828962 = 6366954 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 148 64 64 28 42 0 6366954 = 7865983 := by decide +kernel
private theorem hTR_o8 : triRankFastB 148 201 64 64 28 = 7865983 := by
  apply triRankFastB_of_chunk
  rw [show 201 + 1 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 201 64 64 28 265 8 32 cML_o8 rIL_o8 1073 40 289 0 0 = (1044001, 12539119) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 201 64 64 28 265 8 32 cML_o8 rIL_o8 1073 40 249 1044001 12539119 = (6400491, 108570106) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 201 64 64 28 265 8 32 cML_o8 rIL_o8 1073 40 209 6400491 108570106 = (11749955, 346357288) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 201 64 64 28 265 8 32 cML_o8 rIL_o8 1073 40 169 11749955 346357288 = (15398815, 650924668) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 201 64 64 28 265 8 32 cML_o8 rIL_o8 1073 40 129 15398815 650924668 = (17331025, 886894346) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 201 64 64 28 265 8 32 cML_o8 rIL_o8 1073 40 89 17331025 886894346 = (17759725, 954269687) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 201 64 64 28 265 8 32 cML_o8 rIL_o8 1073 40 49 17759725 954269687 = (17760311, 954383212) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 201 64 64 28 265 8 32 cML_o8 rIL_o8 1073 40 9 17760311 954383212 = (17760311, 954383212) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 201 64 64 28 265 8 32 cML_o8 rIL_o8 1073 9 0 17760311 954383212 = (17760311, 954383212) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 201 64 64 28 265 8 = (17760311, 954383212) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 64 + 265 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win3.lo win3.hi 1 (win3.ones 8) = true := by
  change rowCheck 1251 1400 1 ⟨148, 201, 64, 64, 28, 8, 16397⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win3.o9: S=122, D=166, w=53, t=53, u=24, g=1, A=768
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726]
private theorem hMF_o9 : cFastB 53 53 24 219 53 53 = 750 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_o9 : buildCMid 53 53 24 219 (nmin (166 + 1) 53) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 750 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 166 53 53 24 = (105375, 10094750, 3596450) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 122 53 53 24 80 87 0 = 706242 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 122 53 53 24 80 7 706242 = 3729346 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 122 53 53 24 7 0 3729346 = 3739216 := by decide +kernel
private theorem hTR_o9 : triRankFastB 122 166 53 53 24 = 3739216 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 166 53 53 24 219 1 27 cML_o9 rIL_o9 750 40 232 0 0 = (877401, 4402620) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 166 53 53 24 219 1 27 cML_o9 rIL_o9 750 40 192 877401 4402620 = (4459340, 48535410) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 166 53 53 24 219 1 27 cML_o9 rIL_o9 750 40 152 4459340 48535410 = (7414106, 168410380) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 166 53 53 24 219 1 27 cML_o9 rIL_o9 750 40 112 7414106 168410380 = (9176066, 307937640) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 166 53 53 24 219 1 27 cML_o9 rIL_o9 750 40 72 9176066 307937640 = (9779455, 377525677) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 166 53 53 24 219 1 27 cML_o9 rIL_o9 750 40 32 9779455 377525677 = (9799735, 380500186) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 166 53 53 24 219 1 27 cML_o9 rIL_o9 750 32 0 9799735 380500186 = (9799735, 380500186) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 166 53 53 24 219 1 = (9799735, 380500186) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 53 + 219 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  exact hPK_o9_6
private theorem row_o9_ok : rowCheck win3.lo win3.hi 1 (win3.ones 9) = true := by
  change rowCheck 1251 1400 1 ⟨122, 166, 53, 53, 24, 1, 768⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win3.h0: S=76, D=103, w=32, t=32, u=14, g=1, A=74
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem hMF_h0 : cFastB 32 32 14 135 32 32 = 285 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem hML_h0 : buildCMid 32 32 14 135 (nmin (103 + 1) 32) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 285 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 103 32 32 14 = (25080, 1485325, 513690) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 76 32 32 14 80 24 0 = 420859 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 76 32 32 14 24 0 420859 = 562644 := by decide +kernel
private theorem hTR_h0 : triRankFastB 76 103 32 32 14 = 562644 := by
  apply triRankFastB_of_chunk
  rw [show 103 + 1 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 103 32 32 14 135 1 16 cML_h0 rIL_h0 285 40 127 0 0 = (459921, 2526091) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 103 32 32 14 135 1 16 cML_h0 rIL_h0 285 40 87 459921 2526091 = (1159973, 19733290) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 103 32 32 14 135 1 16 cML_h0 rIL_h0 285 40 47 1159973 19733290 = (1412574, 34919846) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 103 32 32 14 135 1 16 cML_h0 rIL_h0 285 40 7 1412574 34919846 = (1418103, 35415355) := by decide +kernel
private theorem hPK_h0_4 : pluckerChunk 103 32 32 14 135 1 16 cML_h0 rIL_h0 285 7 0 1418103 35415355 = (1418103, 35415355) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 103 32 32 14 135 1 = (1418103, 35415355) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 32 + 135 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_3]
  exact hPK_h0_4
private theorem row_h0_ok : rowCheck win3.lo win3.hi 2 (win3.h0) = true := by
  change rowCheck 1251 1400 2 ⟨76, 103, 32, 32, 14, 1, 74⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win3.h1: S=123, D=167, w=54, t=54, u=25, g=16, A=151
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748]
private theorem hMF_h1 : cFastB 54 54 25 221 54 54 = 780 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem hML_h1 : buildCMid 54 54 25 221 (nmin (167 + 1) 54) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 780 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 167 54 54 25 = (109980, 10616905, 3829475) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 123 54 54 25 80 88 0 = 743099 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 123 54 54 25 80 8 743099 = 3922819 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 123 54 54 25 8 0 3922819 = 3936949 := by decide +kernel
private theorem hTR_h1 : triRankFastB 123 167 54 54 25 = 3936949 := by
  apply triRankFastB_of_chunk
  rw [show 167 + 1 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 167 54 54 25 221 16 27 cML_h1 rIL_h1 780 40 235 0 0 = (794101, 15899889) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 167 54 54 25 221 16 27 cML_h1 rIL_h1 780 40 195 794101 15899889 = (3966581, 112575494) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 167 54 54 25 221 16 27 cML_h1 rIL_h1 780 40 155 3966581 112575494 = (6263501, 264060454) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 167 54 54 25 221 16 27 cML_h1 rIL_h1 780 40 115 6263501 264060454 = (7312831, 373458069) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 167 54 54 25 221 16 27 cML_h1 rIL_h1 780 40 75 7312831 373458069 = (7413923, 387328889) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 167 54 54 25 221 16 27 cML_h1 rIL_h1 780 40 35 7413923 387328889 = (7413923, 387328889) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 167 54 54 25 221 16 27 cML_h1 rIL_h1 780 35 0 7413923 387328889 = (7413923, 387328889) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 167 54 54 25 221 16 = (7413923, 387328889) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 54 + 221 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win3.lo win3.hi 2 (win3.h1) = true := by
  change rowCheck 1251 1400 2 ⟨123, 167, 54, 54, 25, 16, 151⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win3_ok : windowCheck win3 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
