import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

def win7 : WindowCert :=
  { lo := 3101, hi := 3200
    ones := ![
    ⟨98, 133, 42, 41, 18, 0, 80307⟩,
    ⟨111, 151, 48, 48, 20, 1, 30369⟩,
    ⟨124, 169, 53, 53, 23, 2, 7365⟩,
    ⟨147, 200, 64, 63, 29, 3, 1530⟩,
    ⟨144, 196, 63, 62, 28, 4, 13753⟩,
    ⟨155, 211, 67, 66, 30, 5, 16263⟩,
    ⟨165, 224, 72, 71, 32, 6, 19384⟩,
    ⟨175, 238, 76, 75, 34, 7, 22680⟩,
    ⟨226, 307, 98, 97, 42, 12, 46169⟩
    ]
    h0 := ⟨36, 49, 14, 14, 5, 1, 75⟩
    h1 := ⟨109, 148, 47, 46, 20, 14, 149⟩ }

-- Window 7, o0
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
private theorem row_o0_ok : rowCheck win7.lo win7.hi 1 (win7.ones 0) = true := by
  change rowCheck 3101 3200 1 ⟨98, 133, 42, 41, 18, 0, 80307⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Window 7, o1
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 419, 438, 456, 473, 489, 504, 518, 531, 543, 554, 564, 573, 581, 588, 594, 599, 603, 606, 608]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597]
private theorem hMF_o1 : cFastB 48 48 20 199 48 48 = 609 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 609 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 48 48 20 199 (nmin (151 + 1) 48) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 609 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 151 48 48 20 = (77952, 6788320, 2388288) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 111 48 48 20 80 72 0 = 633166 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 111 48 48 20 72 0 633166 = 2522037 := by decide +kernel
private theorem hTR_o1 : triRankFastB 111 151 48 48 20 = 2522037 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 151 48 48 20 199 1 24 cML_o1 rIL_o1 609 40 207 0 0 = (788151, 3958785) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 151 48 48 20 199 1 24 cML_o1 rIL_o1 609 40 167 788151 3958785 = (3475272, 42212664) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 151 48 48 20 199 1 24 cML_o1 rIL_o1 609 40 127 3475272 42212664 = (5426783, 132151006) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 151 48 48 20 199 1 24 cML_o1 rIL_o1 609 40 87 5426783 132151006 = (6405178, 214556545) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 151 48 48 20 199 1 24 cML_o1 rIL_o1 609 40 47 6405178 214556545 = (6568489, 233647810) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 151 48 48 20 199 1 24 cML_o1 rIL_o1 609 40 7 6568489 233647810 = (6568489, 233647810) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 151 48 48 20 199 1 24 cML_o1 rIL_o1 609 7 0 6568489 233647810 = (6568489, 233647810) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 151 48 48 20 199 1 = (6568489, 233647810) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 48 + 199 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win7.lo win7.hi 1 (win7.ones 1) = true := by
  change rowCheck 3101 3200 1 ⟨111, 151, 48, 48, 20, 1, 30369⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Window 7, o2
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 491, 513, 534, 554, 573, 591, 608, 624, 639, 653, 666, 678, 689, 699, 708, 716, 723, 729, 734, 738, 741, 743]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720]
private theorem hMF_o2 : cFastB 53 53 23 222 53 53 = 744 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 744 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 53 53 23 222 (nmin (169 + 1) 53) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 744 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 169 53 53 23 = (106764, 10388596, 3631812) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 124 53 53 23 80 90 0 = 674200 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 124 53 53 23 80 10 674200 = 3828320 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 124 53 53 23 10 0 3828320 = 3854115 := by decide +kernel
private theorem hTR_o2 : triRankFastB 124 169 53 53 23 = 3854115 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 169 53 53 23 222 2 27 cML_o2 rIL_o2 744 40 235 0 0 = (889301, 5351099) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 169 53 53 23 222 2 27 cML_o2 rIL_o2 744 40 195 889301 5351099 = (4490388, 54921290) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 169 53 53 23 222 2 27 cML_o2 rIL_o2 744 40 155 4490388 54921290 = (7431634, 182111046) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 169 53 53 23 222 2 27 cML_o2 rIL_o2 744 40 115 7431634 182111046 = (9187114, 326081966) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 169 53 53 23 222 2 27 cML_o2 rIL_o2 744 40 75 9187114 326081966 = (9790354, 397405100) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 169 53 53 23 222 2 27 cML_o2 rIL_o2 744 40 35 9790354 397405100 = (9810634, 400440444) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 169 53 53 23 222 2 27 cML_o2 rIL_o2 744 35 0 9810634 400440444 = (9810634, 400440444) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 169 53 53 23 222 2 = (9810634, 400440444) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 53 + 222 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win7.lo win7.hi 1 (win7.ones 2) = true := by
  change rowCheck 3101 3200 1 ⟨124, 169, 53, 53, 23, 2, 7365⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Window 7, o3
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 674, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071]
private theorem hMF_o3 : cFastB 64 63 29 264 63 64 = 1079 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1079 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 64 63 29 264 (nmin (200 + 1) 63) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1079 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 200 64 63 29 = (182383, 21055506, 7521297) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 147 64 63 29 80 121 0 = 833106 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 147 64 63 29 80 41 833106 = 6377991 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 147 64 63 29 41 0 6377991 = 7786791 := by decide +kernel
private theorem hTR_o3 : triRankFastB 147 200 64 63 29 = 7786791 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 200 64 63 29 264 3 32 cML_o3 rIL_o3 1079 40 288 0 0 = (1067801, 7485070) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 200 64 63 29 264 3 32 cML_o3 rIL_o3 1079 40 248 1067801 7485070 = (6604854, 75583969) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 200 64 63 29 264 3 32 cML_o3 rIL_o3 1079 40 208 6604854 75583969 = (12365432, 275695670) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 200 64 63 29 264 3 32 cML_o3 rIL_o3 1079 40 168 12365432 275695670 = (16457372, 572769630) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 200 64 63 29 264 3 32 cML_o3 rIL_o3 1079 40 128 16457372 572769630 = (18822917, 836330660) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 200 64 63 29 264 3 32 cML_o3 rIL_o3 1079 40 88 18822917 836330660 = (19574457, 947166059) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 200 64 63 29 264 3 32 cML_o3 rIL_o3 1079 40 48 19574457 947166059 = (19596641, 951161113) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 200 64 63 29 264 3 32 cML_o3 rIL_o3 1079 40 8 19596641 951161113 = (19596641, 951161113) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 200 64 63 29 264 3 32 cML_o3 rIL_o3 1079 8 0 19596641 951161113 = (19596641, 951161113) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 200 64 63 29 264 3 = (19596641, 951161113) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 64 + 264 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win7.lo win7.hi 1 (win7.ones 3) = true := by
  change rowCheck 3101 3200 1 ⟨147, 200, 64, 63, 29, 3, 1530⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Window 7, o4
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 666, 693, 719, 744, 768, 791, 813, 834, 854, 873, 891, 908, 924, 939, 953, 966, 978, 989, 999, 1008, 1016, 1023, 1029, 1034, 1038, 1041]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026]
private theorem hMF_o4 : cFastB 63 62 28 259 62 63 = 1043 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1043 = 32 := by decide +kernel
private theorem hML_o4 : buildCMid 63 62 28 259 (nmin (196 + 1) 62) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1043 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 196 63 62 28 = (172648, 19543727, 6995464) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 144 63 62 28 80 117 0 = 824422 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 144 63 62 28 80 37 824422 = 6156295 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 144 63 62 28 37 0 6156295 = 7212280 := by decide +kernel
private theorem hTR_o4 : triRankFastB 144 196 63 62 28 = 7212280 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 196 63 62 28 259 4 32 cML_o4 rIL_o4 1043 40 282 0 0 = (1038051, 8315676) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 196 63 62 28 259 4 32 cML_o4 rIL_o4 1043 40 242 1038051 8315676 = (6306808, 80145215) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 196 63 62 28 259 4 32 cML_o4 rIL_o4 1043 40 202 6306808 80145215 = (11598592, 280025895) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 196 63 62 28 259 4 32 cML_o4 rIL_o4 1043 40 162 11598592 280025895 = (15258492, 558611755) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 196 63 62 28 259 4 32 cML_o4 rIL_o4 1043 40 122 15258492 558611755 = (17249843, 787035442) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 196 63 62 28 259 4 32 cML_o4 rIL_o4 1043 40 82 17249843 787035442 = (17754673, 862701880) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 196 63 62 28 259 4 32 cML_o4 rIL_o4 1043 40 42 17754673 862701880 = (17757927, 863301153) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 196 63 62 28 259 4 32 cML_o4 rIL_o4 1043 40 2 17757927 863301153 = (17757927, 863301153) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 196 63 62 28 259 4 32 cML_o4 rIL_o4 1043 2 0 17757927 863301153 = (17757927, 863301153) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 196 63 62 28 259 4 = (17757927, 863301153) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 63 + 259 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win7.lo win7.hi 1 (win7.ones 4) = true := by
  change rowCheck 3101 3200 1 ⟨144, 196, 63, 62, 28, 4, 13753⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Window 7, o5
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 743, 772, 800, 827, 853, 878, 902, 925, 947, 968, 988, 1007, 1025, 1042, 1058, 1073, 1087, 1100, 1112, 1123, 1133, 1142, 1150, 1157, 1163, 1168, 1172, 1175]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145]
private theorem hMF_o5 : cFastB 67 66 30 278 66 67 = 1177 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1177 = 34 := by decide +kernel
private theorem hML_o5 : buildCMid 67 66 30 278 (nmin (211 + 1) 66) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1177 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 211 67 66 30 = (210128, 25567772, 9067271) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 155 67 66 30 80 132 0 = 847927 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 155 67 66 30 80 52 847927 = 6819710 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 155 67 66 30 52 0 6819710 = 9462478 := by decide +kernel
private theorem hTR_o5 : triRankFastB 155 211 67 66 30 = 9462478 := by
  apply triRankFastB_of_chunk
  rw [show 211 + 1 = 80 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 132 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 211 67 66 30 278 5 34 cML_o5 rIL_o5 1177 40 305 0 0 = (1121351, 10101173) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 211 67 66 30 278 5 34 cML_o5 rIL_o5 1177 40 265 1121351 10101173 = (7188283, 95159880) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 211 67 66 30 278 5 34 cML_o5 rIL_o5 1177 40 225 7188283 95159880 = (13858293, 336213042) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 211 67 66 30 278 5 34 cML_o5 rIL_o5 1177 40 185 13858293 336213042 = (18709753, 695516662) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 211 67 66 30 278 5 34 cML_o5 rIL_o5 1177 40 145 18709753 695516662 = (21678013, 1031404282) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 211 67 66 30 278 5 34 cML_o5 rIL_o5 1177 40 105 21678013 1031404282 = (22819189, 1202806816) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 211 67 66 30 278 5 34 cML_o5 rIL_o5 1177 40 65 22819189 1202806816 = (22901203, 1217802940) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 211 67 66 30 278 5 34 cML_o5 rIL_o5 1177 40 25 22901203 1217802940 = (22901203, 1217802940) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 211 67 66 30 278 5 34 cML_o5 rIL_o5 1177 25 0 22901203 1217802940 = (22901203, 1217802940) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 211 67 66 30 278 5 = (22901203, 1217802940) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 67 + 278 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win7.lo win7.hi 1 (win7.ones 5) = true := by
  change rowCheck 3101 3200 1 ⟨155, 211, 67, 66, 30, 5, 16263⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Window 7, o6
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 857, 888, 918, 947, 975, 1002, 1028, 1053, 1077, 1100, 1122, 1143, 1163, 1182, 1200, 1217, 1233, 1248, 1262, 1275, 1287, 1298, 1308, 1317, 1325, 1332, 1338, 1343, 1347, 1350]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343]
private theorem hMF_o6 : cFastB 72 71 32 296 71 72 = 1352 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1352 = 36 := by decide +kernel
private theorem hML_o6 : buildCMid 72 71 32 296 (nmin (224 + 1) 71) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1352 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 224 72 71 32 = (255564, 33064520, 11843200) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 165 72 71 32 80 145 0 = 941190 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 165 72 71 32 80 65 941190 = 7588884 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 165 72 71 32 65 0 7588884 = 12265459 := by decide +kernel
private theorem hTR_o6 : triRankFastB 165 224 72 71 32 = 12265459 := by
  apply triRankFastB_of_chunk
  rw [show 224 + 1 = 80 + 145 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 145 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 224 72 71 32 296 6 36 cML_o6 rIL_o6 1352 40 328 0 0 = (1192751, 11934592) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 224 72 71 32 296 6 36 cML_o6 rIL_o6 1352 40 288 1192751 11934592 = (8002131, 110249886) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 224 72 71 32 296 6 36 cML_o6 rIL_o6 1352 40 248 8002131 110249886 = (16368905, 393144667) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 224 72 71 32 296 6 36 cML_o6 rIL_o6 1352 40 208 16368905 393144667 = (22695837, 841077357) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 224 72 71 32 296 6 36 cML_o6 rIL_o6 1352 40 168 22695837 841077357 = (26859717, 1299730757) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 224 72 71 32 296 6 36 cML_o6 rIL_o6 1352 40 128 26859717 1299730757 = (28872658, 1598147741) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 224 72 71 32 296 6 36 cML_o6 rIL_o6 1352 40 88 28872658 1598147741 = (29226388, 1662748130) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 224 72 71 32 296 6 36 cML_o6 rIL_o6 1352 40 48 29226388 1662748130 = (29226388, 1662748130) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 224 72 71 32 296 6 36 cML_o6 rIL_o6 1352 40 8 29226388 1662748130 = (29226388, 1662748130) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 224 72 71 32 296 6 36 cML_o6 rIL_o6 1352 8 0 29226388 1662748130 = (29226388, 1662748130) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 224 72 71 32 296 6 = (29226388, 1662748130) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 72 + 296 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win7.lo win7.hi 1 (win7.ones 6) = true := by
  change rowCheck 3101 3200 1 ⟨165, 224, 72, 71, 32, 6, 19384⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Window 7, o7
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 910, 944, 977, 1009, 1040, 1070, 1099, 1127, 1154, 1180, 1205, 1229, 1252, 1274, 1295, 1315, 1334, 1352, 1369, 1385, 1400, 1414, 1427, 1439, 1450, 1460, 1469, 1477, 1484, 1490, 1495, 1499, 1502]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476]
private theorem hMF_o7 : cFastB 76 75 34 314 75 76 = 1504 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1504 = 38 := by decide +kernel
private theorem hML_o7 : buildCMid 76 75 34 314 (nmin (238 + 1) 75) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1504 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 238 76 75 34 = (302342, 41527459, 14804967) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 175 76 75 34 80 159 0 = 962078 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 175 76 75 34 80 79 962078 = 7953191 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 175 76 75 34 79 0 7953191 = 15365022 := by decide +kernel
private theorem hTR_o7 : triRankFastB 175 238 76 75 34 = 15365022 := by
  apply triRankFastB_of_chunk
  rw [show 238 + 1 = 80 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 159 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 238 76 75 34 314 7 38 cML_o7 rIL_o7 1504 40 350 0 0 = (1270101, 13976100) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 238 76 75 34 314 7 38 cML_o7 rIL_o7 1504 40 310 1270101 13976100 = (8737504, 126965146) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 238 76 75 34 314 7 38 cML_o7 rIL_o7 1504 40 270 8737504 126965146 = (18862069, 454811265) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 238 76 75 34 314 7 38 cML_o7 rIL_o7 1504 40 230 18862069 454811265 = (26766545, 996714015) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 238 76 75 34 314 7 38 cML_o7 rIL_o7 1504 40 190 26766545 996714015 = (32265745, 1590929935) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 238 76 75 34 314 7 38 cML_o7 rIL_o7 1504 40 150 32265745 1590929935 = (35358955, 2045148159) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 238 76 75 34 314 7 38 cML_o7 rIL_o7 1504 40 110 35358955 2045148159 = (36281835, 2214276668) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 238 76 75 34 314 7 38 cML_o7 rIL_o7 1504 40 70 36281835 2214276668 = (36306251, 2219585517) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 238 76 75 34 314 7 38 cML_o7 rIL_o7 1504 40 30 36306251 2219585517 = (36306251, 2219585517) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 238 76 75 34 314 7 38 cML_o7 rIL_o7 1504 30 0 36306251 2219585517 = (36306251, 2219585517) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 238 76 75 34 314 7 = (36306251, 2219585517) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 76 + 314 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win7.lo win7.hi 1 (win7.ones 7) = true := by
  change rowCheck 3101 3200 1 ⟨175, 238, 76, 75, 34, 7, 22680⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Window 7, o8
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1247, 1290, 1333, 1376, 1419, 1462, 1505, 1548, 1590, 1631, 1671, 1710, 1748, 1785, 1821, 1856, 1890, 1923, 1955, 1986, 2016, 2045, 2073, 2100, 2126, 2151, 2175, 2198, 2220, 2241, 2261, 2280, 2298, 2315, 2331, 2346, 2360, 2373, 2385, 2396, 2406, 2415, 2423, 2430, 2436, 2441, 2445, 2448]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956, 991, 1026, 1062, 1098, 1135, 1172, 1210, 1248, 1287, 1326, 1366, 1406, 1447, 1488, 1530, 1572, 1615, 1658, 1702, 1746, 1791, 1836, 1882, 1928, 1975, 2022, 2070, 2118, 2167, 2216, 2266, 2316, 2367, 2418]
private theorem hMF_o8 : cFastB 98 97 42 405 97 98 = 2450 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2450 = 49 := by decide +kernel
private theorem hML_o8 : buildCMid 98 97 42 405 (nmin (307 + 1) 97) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 12 2450 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 307 98 97 42 = (634599, 112433048, 39944996) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 226 98 97 42 80 228 0 = 1202789 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 226 98 97 42 80 148 1202789 = 10093358 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 226 98 97 42 80 68 10093358 = 32578869 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 226 98 97 42 68 0 32578869 = 41670610 := by decide +kernel
private theorem hTR_o8 : triRankFastB 226 307 98 97 42 = 41670610 := by
  apply triRankFastB_of_chunk
  rw [show 307 + 1 = 80 + 228 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 228 = 80 + 148 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 148 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 307 98 97 42 405 12 49 cML_o8 rIL_o8 2450 40 463 0 0 = (1650901, 26409101) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 307 98 97 42 405 12 49 cML_o8 rIL_o8 2450 40 423 1650901 26409101 = (11687091, 226721481) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 307 98 97 42 405 12 49 cML_o8 rIL_o8 2450 40 383 11687091 226721481 = (32829326, 816308532) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 307 98 97 42 405 12 49 cML_o8 rIL_o8 2450 40 343 32829326 816308532 = (52684875, 1928465766) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 307 98 97 42 405 12 49 cML_o8 rIL_o8 2450 40 303 52684875 1928465766 = (68726506, 3445620413) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 307 98 97 42 405 12 49 cML_o8 rIL_o8 2450 40 263 68726506 3445620413 = (80848146, 5073946633) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 307 98 97 42 405 12 49 cML_o8 rIL_o8 2450 40 223 80848146 5073946633 = (89049786, 6499845653) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 307 98 97 42 405 12 49 cML_o8 rIL_o8 2450 40 183 89049786 6499845653 = (93354839, 7415123848) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 307 98 97 42 405 12 49 cML_o8 rIL_o8 2450 40 143 93354839 7415123848 = (94492479, 7699459780) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 307 98 97 42 405 12 49 cML_o8 rIL_o8 2450 40 103 94492479 7699459780 = (94513535, 7705502590) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 307 98 97 42 405 12 49 cML_o8 rIL_o8 2450 40 63 94513535 7705502590 = (94513535, 7705502590) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 307 98 97 42 405 12 49 cML_o8 rIL_o8 2450 40 23 94513535 7705502590 = (94513535, 7705502590) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 307 98 97 42 405 12 49 cML_o8 rIL_o8 2450 23 0 94513535 7705502590 = (94513535, 7705502590) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 307 98 97 42 405 12 = (94513535, 7705502590) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 98 + 405 = 40 + 463 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 463 = 40 + 423 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 423 = 40 + 383 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 383 = 40 + 343 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 343 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win7.lo win7.hi 1 (win7.ones 8) = true := by
  change rowCheck 3101 3200 1 ⟨226, 307, 98, 97, 42, 12, 46169⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Window 7, h0
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem hMF_h0 : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 60 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 36 14 14 5 50 0 0 = 28020 := by decide +kernel
private theorem hTR_h0 : triRankFastB 36 49 14 14 5 = 28020 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 49 14 14 5 63 1 7 cML_h0 rIL_h0 60 40 37 0 0 = (57736, 598529) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 49 14 14 5 63 1 7 cML_h0 rIL_h0 60 37 0 57736 598529 = (65757, 861247) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 49 14 14 5 63 1 = (65757, 861247) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 14 + 63 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win7.lo win7.hi 2 (win7.h0) = true := by
  change rowCheck 3101 3200 2 ⟨36, 49, 14, 14, 5, 1, 75⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Window 7, h1
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585]
private theorem hMF_h1 : cFastB 47 46 20 195 46 47 = 587 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 587 = 24 := by decide +kernel
private theorem hML_h1 : buildCMid 47 46 20 195 (nmin (148 + 1) 46) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 14 587 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 148 47 46 20 = (73692, 6287927, 2214108) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 109 47 46 20 80 69 0 = 627397 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 109 47 46 20 69 0 627397 = 2348484 := by decide +kernel
private theorem hTR_h1 : triRankFastB 109 148 47 46 20 = 2348484 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 148 47 46 20 195 14 24 cML_h1 rIL_h1 587 40 202 0 0 = (692951, 12493724) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 148 47 46 20 195 14 24 cML_h1 rIL_h1 587 40 162 692951 12493724 = (2815951, 80781246) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 148 47 46 20 195 14 24 cML_h1 rIL_h1 587 40 122 2815951 80781246 = (4073891, 168707946) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 148 47 46 20 195 14 24 cML_h1 rIL_h1 587 40 82 4073891 168707946 = (4420477, 205229931) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 148 47 46 20 195 14 24 cML_h1 rIL_h1 587 40 42 4420477 205229931 = (4421096, 205316999) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 148 47 46 20 195 14 24 cML_h1 rIL_h1 587 40 2 4421096 205316999 = (4421096, 205316999) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 148 47 46 20 195 14 24 cML_h1 rIL_h1 587 2 0 4421096 205316999 = (4421096, 205316999) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 148 47 46 20 195 14 = (4421096, 205316999) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 47 + 195 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win7.lo win7.hi 2 (win7.h1) = true := by
  change rowCheck 3101 3200 2 ⟨109, 148, 47, 46, 20, 14, 149⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win7_ok : windowCheck win7 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
