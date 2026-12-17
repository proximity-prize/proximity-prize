import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

def win9 : WindowCert :=
  { lo := 3301, hi := 3375
    ones := ![
    ⟨98, 133, 42, 41, 18, 0, 89143⟩,
    ⟨112, 152, 48, 46, 21, 1, 103133⟩,
    ⟨126, 171, 54, 52, 24, 2, 9218⟩,
    ⟨147, 200, 64, 63, 28, 3, 1977⟩,
    ⟨158, 215, 68, 66, 29, 4, 3101⟩,
    ⟨159, 216, 69, 68, 30, 5, 18762⟩,
    ⟨169, 230, 74, 73, 33, 6, 16186⟩,
    ⟨180, 245, 78, 77, 35, 7, 20918⟩,
    ⟨235, 320, 102, 102, 43, 12, 47245⟩
    ]
    h0 := ⟨33, 45, 13, 13, 5, 1, 75⟩
    h1 := ⟨108, 147, 47, 46, 21, 14, 149⟩ }

-- Window 9, o0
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
private theorem row_o0_ok : rowCheck win9.lo win9.hi 1 (win9.ones 0) = true := by
  change rowCheck 3301 3375 1 ⟨98, 133, 42, 41, 18, 0, 89143⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Window 9, o1
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 406, 426, 445, 463, 480, 496, 511, 525, 538, 550, 561, 571, 580, 588, 595, 601, 606, 610]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597]
private theorem hMF_o1 : cFastB 48 46 21 200 46 48 = 613 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 613 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 48 46 21 200 (nmin (152 + 1) 46) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 613 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 152 48 46 21 = (79147, 6928744, 2432951) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 112 48 46 21 80 73 0 = 636209 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 112 48 46 21 73 0 636209 = 2596608 := by decide +kernel
private theorem hTR_o1 : triRankFastB 112 152 48 46 21 = 2596608 := by
  apply triRankFastB_of_chunk
  rw [show 152 + 1 = 80 + 73 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 152 48 46 21 200 1 24 cML_o1 rIL_o1 613 40 208 0 0 = (794101, 3988374) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 152 48 46 21 200 1 24 cML_o1 rIL_o1 613 40 168 794101 3988374 = (3525570, 42670108) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 152 48 46 21 200 1 24 cML_o1 rIL_o1 613 40 128 3525570 42670108 = (5517245, 134445757) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 152 48 46 21 200 1 24 cML_o1 rIL_o1 613 40 88 5517245 134445757 = (6529069, 219718189) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 152 48 46 21 200 1 24 cML_o1 rIL_o1 613 40 48 6529069 219718189 = (6707897, 240655891) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 152 48 46 21 200 1 24 cML_o1 rIL_o1 613 40 8 6707897 240655891 = (6707897, 240655891) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 152 48 46 21 200 1 24 cML_o1 rIL_o1 613 8 0 6707897 240655891 = (6707897, 240655891) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 152 48 46 21 200 1 = (6707897, 240655891) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 48 + 200 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win9.lo win9.hi 1 (win9.ones 1) = true := by
  change rowCheck 3301 3375 1 ⟨112, 152, 48, 46, 21, 1, 103133⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Window 9, o2
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 499, 522, 544, 565, 585, 604, 622, 639, 655, 670, 684, 697, 709, 720, 730, 739, 747, 754, 760, 765, 769]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747]
private theorem hMF_o2 : cFastB 54 52 24 225 52 54 = 772 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 772 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 54 52 24 225 (nmin (171 + 1) 52) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 772 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 171 54 52 24 = (112019, 11034044, 3884220) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 126 54 52 24 80 92 0 = 706752 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 126 54 52 24 80 12 706752 = 4086847 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 126 54 52 24 12 0 4086847 = 4129708 := by decide +kernel
private theorem hTR_o2 : triRankFastB 126 171 54 52 24 = 4129708 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 171 54 52 24 225 2 27 cML_o2 rIL_o2 772 40 239 0 0 = (901201, 5422177) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 171 54 52 24 225 2 27 cML_o2 rIL_o2 772 40 199 901201 5422177 = (4658123, 55893558) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 171 54 52 24 225 2 27 cML_o2 rIL_o2 772 40 159 4658123 55893558 = (7791323, 188253522) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 171 54 52 24 225 2 27 cML_o2 rIL_o2 772 40 119 7791323 188253522 = (9695243, 342509462) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 171 54 52 24 225 2 27 cML_o2 rIL_o2 772 40 79 9695243 342509462 = (10394278, 424683455) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 171 54 52 24 225 2 27 cML_o2 rIL_o2 772 40 39 10394278 424683455 = (10427648, 429652465) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 171 54 52 24 225 2 27 cML_o2 rIL_o2 772 39 0 10427648 429652465 = (10427648, 429652465) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 171 54 52 24 225 2 = (10427648, 429652465) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 54 + 225 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win9.lo win9.hi 1 (win9.ones 2) = true := by
  change rowCheck 3301 3375 1 ⟨126, 171, 54, 52, 24, 2, 9218⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Window 9, o3
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 695, 722, 748, 773, 797, 820, 842, 863, 883, 902, 920, 937, 953, 968, 982, 995, 1007, 1018, 1028, 1037, 1045, 1052, 1058, 1063, 1067, 1070]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071]
private theorem hMF_o3 : cFastB 64 63 28 264 63 64 = 1072 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1072 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 64 63 28 264 (nmin (200 + 1) 63) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1072 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 200 64 63 28 = (181200, 20918292, 7449162) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 147 64 63 28 80 121 0 = 827586 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 147 64 63 28 80 41 827586 = 6335186 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 147 64 63 28 41 0 6335186 = 7736979 := by decide +kernel
private theorem hTR_o3 : triRankFastB 147 200 64 63 28 = 7736979 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 200 64 63 28 264 3 32 cML_o3 rIL_o3 1072 40 288 0 0 = (1067801, 7485070) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 200 64 63 28 264 3 32 cML_o3 rIL_o3 1072 40 248 1067801 7485070 = (6582352, 75569799) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 200 64 63 28 264 3 32 cML_o3 rIL_o3 1072 40 208 6582352 75569799 = (12299694, 275016830) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 200 64 63 28 264 3 32 cML_o3 rIL_o3 1072 40 168 12299694 275016830 = (16359014, 570350310) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 200 64 63 28 264 3 32 cML_o3 rIL_o3 1072 40 128 16359014 570350310 = (18703139, 831902060) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 200 64 63 28 264 3 32 cML_o3 rIL_o3 1072 40 88 18703139 831902060 = (19444459, 941358665) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 200 64 63 28 264 3 32 cML_o3 rIL_o3 1072 40 48 19444459 941358665 = (19465691, 945187168) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 200 64 63 28 264 3 32 cML_o3 rIL_o3 1072 40 8 19465691 945187168 = (19465691, 945187168) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 200 64 63 28 264 3 32 cML_o3 rIL_o3 1072 8 0 19465691 945187168 = (19465691, 945187168) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 200 64 63 28 264 3 = (19465691, 945187168) := by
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
private theorem row_o3_ok : rowCheck win9.lo win9.hi 1 (win9.ones 3) = true := by
  change rowCheck 3301 3375 1 ⟨147, 200, 64, 63, 28, 3, 1977⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Window 9, o4
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 794, 822, 849, 875, 900, 924, 947, 969, 990, 1010, 1029, 1047, 1064, 1080, 1095, 1109, 1122, 1134, 1145, 1155, 1164, 1172, 1179, 1185, 1190, 1194]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195]
private theorem hMF_o4 : cFastB 68 66 29 283 66 68 = 1197 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1197 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 68 66 29 283 (nmin (215 + 1) 66) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1197 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 215 68 66 29 = (217954, 27002940, 9494331) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 158 68 66 29 80 136 0 = 841640 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 158 68 66 29 80 56 841640 = 6863136 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 158 68 66 29 56 0 6863136 = 10020563 := by decide +kernel
private theorem hTR_o4 : triRankFastB 158 215 68 66 29 = 10020563 := by
  apply triRankFastB_of_chunk
  rw [show 215 + 1 = 80 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 136 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 215 68 66 29 283 4 34 cML_o4 rIL_o4 1197 40 311 0 0 = (1151101, 9217017) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 215 68 66 29 283 4 34 cML_o4 rIL_o4 1197 40 271 1151101 9217017 = (7432403, 90113960) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 215 68 66 29 283 4 34 cML_o4 rIL_o4 1197 40 231 7432403 90113960 = (14508300, 328431702) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 215 68 66 29 283 4 34 cML_o4 rIL_o4 1197 40 191 14508300 328431702 = (19760393, 701444488) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 215 68 66 29 283 4 34 cML_o4 rIL_o4 1197 40 151 19760393 701444488 = (23097293, 1069290188) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 215 68 66 29 283 4 34 cML_o4 rIL_o4 1197 40 111 23097293 1069290188 = (24548248, 1283710452) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 215 68 66 29 283 4 34 cML_o4 rIL_o4 1197 40 71 24548248 1283710452 = (24718504, 1314506348) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 215 68 66 29 283 4 34 cML_o4 rIL_o4 1197 40 31 24718504 1314506348 = (24718504, 1314506348) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 215 68 66 29 283 4 34 cML_o4 rIL_o4 1197 31 0 24718504 1314506348 = (24718504, 1314506348) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 215 68 66 29 283 4 = (24718504, 1314506348) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 68 + 283 = 40 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 311 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win9.lo win9.hi 1 (win9.ones 4) = true := by
  change rowCheck 3301 3375 1 ⟨158, 215, 68, 66, 29, 4, 3101⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Window 9, o5
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 805, 834, 862, 889, 915, 940, 964, 987, 1009, 1030, 1050, 1069, 1087, 1104, 1120, 1135, 1149, 1162, 1174, 1185, 1195, 1204, 1212, 1219, 1225, 1230, 1234, 1237]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215]
private theorem hMF_o5 : cFastB 69 68 30 285 68 69 = 1239 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1239 = 35 := by decide +kernel
private theorem hML_o5 : buildCMid 69 68 30 285 (nmin (216 + 1) 68) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1239 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 216 69 68 30 = (226152, 28190770, 10022008) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 159 69 68 30 80 137 0 = 886579 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 159 69 68 30 80 57 886579 = 7122214 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 159 69 68 30 57 0 7122214 = 10464181 := by decide +kernel
private theorem hTR_o5 : triRankFastB 159 216 69 68 30 = 10464181 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 216 69 68 30 285 5 35 cML_o5 rIL_o5 1239 40 314 0 0 = (1151101, 10368118) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 216 69 68 30 285 5 35 cML_o5 rIL_o5 1239 40 274 1151101 10368118 = (7515466, 98032921) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 216 69 68 30 285 5 35 cML_o5 rIL_o5 1239 40 234 7515466 98032921 = (14818028, 350486070) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 216 69 68 30 285 5 35 cML_o5 rIL_o5 1239 40 194 14818028 350486070 = (20229359, 740088437) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 216 69 68 30 285 5 35 cML_o5 rIL_o5 1239 40 154 20229359 740088437 = (23658299, 1121457937) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 216 69 68 30 285 5 35 cML_o5 rIL_o5 1239 40 114 23658299 1121457937 = (25136394, 1341366415) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 216 69 68 30 285 5 35 cML_o5 rIL_o5 1239 40 74 25136394 1341366415 = (25305098, 1372064679) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 216 69 68 30 285 5 35 cML_o5 rIL_o5 1239 40 34 25305098 1372064679 = (25305098, 1372064679) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 216 69 68 30 285 5 35 cML_o5 rIL_o5 1239 34 0 25305098 1372064679 = (25305098, 1372064679) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 216 69 68 30 285 5 = (25305098, 1372064679) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 69 + 285 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win9.lo win9.hi 1 (win9.ones 5) = true := by
  change rowCheck 3301 3375 1 ⟨159, 216, 69, 68, 30, 5, 18762⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Window 9, o6
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 867, 900, 932, 963, 993, 1022, 1050, 1077, 1103, 1128, 1152, 1175, 1197, 1218, 1238, 1257, 1275, 1292, 1308, 1323, 1337, 1350, 1362, 1373, 1383, 1392, 1400, 1407, 1413, 1418, 1422, 1425]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419]
private theorem hMF_o6 : cFastB 74 73 33 304 73 74 = 1427 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1427 = 37 := by decide +kernel
private theorem hML_o6 : buildCMid 74 73 33 304 (nmin (230 + 1) 73) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1427 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 230 74 73 33 = (276875, 36786287, 13192622) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 169 74 73 33 80 151 0 = 951905 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 169 74 73 33 80 71 951905 = 7777815 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 169 74 73 33 71 0 7777815 = 13560167 := by decide +kernel
private theorem hTR_o6 : triRankFastB 169 230 74 73 33 = 13560167 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 80 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 151 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 230 74 73 33 304 6 37 cML_o6 rIL_o6 1427 40 338 0 0 = (1228451, 12290626) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 230 74 73 33 304 6 37 cML_o6 rIL_o6 1427 40 298 1228451 12290626 = (8357589, 113921033) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 230 74 73 33 304 6 37 cML_o6 rIL_o6 1427 40 258 8357589 113921033 = (17567906, 410994086) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 230 74 73 33 304 6 37 cML_o6 rIL_o6 1427 40 218 17567906 410994086 = (24660422, 897514769) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 230 74 73 33 304 6 37 cML_o6 rIL_o6 1427 40 178 24660422 897514769 = (29470442, 1417087209) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 230 74 73 33 304 6 37 cML_o6 rIL_o6 1427 40 138 29470442 1417087209 = (32001028, 1787769337) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 230 74 73 33 304 6 37 cML_o6 rIL_o6 1427 40 98 32001028 1787769337 = (32605638, 1897810292) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 230 74 73 33 304 6 37 cML_o6 rIL_o6 1427 40 58 32605638 1897810292 = (32609072, 1898558482) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 230 74 73 33 304 6 37 cML_o6 rIL_o6 1427 40 18 32609072 1898558482 = (32609072, 1898558482) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 230 74 73 33 304 6 37 cML_o6 rIL_o6 1427 18 0 32609072 1898558482 = (32609072, 1898558482) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 230 74 73 33 304 6 = (32609072, 1898558482) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 74 + 304 = 40 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 338 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win9.lo win9.hi 1 (win9.ones 6) = true := by
  change rowCheck 3301 3375 1 ⟨169, 230, 74, 73, 33, 6, 16186⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Window 9, o7
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 989, 1023, 1056, 1088, 1119, 1149, 1178, 1206, 1233, 1259, 1284, 1308, 1331, 1353, 1374, 1394, 1413, 1431, 1448, 1464, 1479, 1493, 1506, 1518, 1529, 1539, 1548, 1556, 1563, 1569, 1574, 1578, 1581]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556]
private theorem hMF_o7 : cFastB 78 77 35 323 77 78 = 1583 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1583 = 39 := by decide +kernel
private theorem hML_o7 : buildCMid 78 77 35 323 (nmin (245 + 1) 77) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1583 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 245 78 77 35 = (327720, 46319784, 16477818) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 180 78 77 35 80 166 0 = 971732 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 180 78 77 35 80 86 971732 = 8120694 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 180 78 77 35 80 6 8120694 = 17108080 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 180 78 77 35 6 0 17108080 = 17117950 := by decide +kernel
private theorem hTR_o7 : triRankFastB 180 245 78 77 35 = 17117950 := by
  apply triRankFastB_of_chunk
  rw [show 245 + 1 = 80 + 166 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 166 = 80 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 86 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 245 78 77 35 323 7 39 cML_o7 rIL_o7 1583 40 361 0 0 = (1311751, 14433123) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 245 78 77 35 323 7 39 cML_o7 rIL_o7 1583 40 321 1311751 14433123 = (9094893, 131512619) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 245 78 77 35 323 7 39 cML_o7 rIL_o7 1583 40 281 9094893 131512619 = (20227937, 475907126) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 245 78 77 35 323 7 39 cML_o7 rIL_o7 1583 40 241 20227937 475907126 = (29068912, 1062813216) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 245 78 77 35 323 7 39 cML_o7 rIL_o7 1583 40 201 29068912 1062813216 = (35380092, 1731195436) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 245 78 77 35 323 7 39 cML_o7 rIL_o7 1583 40 161 35380092 1731195436 = (39158473, 2278808223) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 245 78 77 35 323 7 39 cML_o7 rIL_o7 1583 40 121 39158473 2278808223 = (40539628, 2530248237) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 245 78 77 35 323 7 39 cML_o7 rIL_o7 1583 40 81 40539628 2530248237 = (40633942, 2550591153) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 245 78 77 35 323 7 39 cML_o7 rIL_o7 1583 40 41 40633942 2550591153 = (40633942, 2550591153) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 245 78 77 35 323 7 39 cML_o7 rIL_o7 1583 40 1 40633942 2550591153 = (40633942, 2550591153) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 245 78 77 35 323 7 39 cML_o7 rIL_o7 1583 1 0 40633942 2550591153 = (40633942, 2550591153) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 245 78 77 35 323 7 = (40633942, 2550591153) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 78 + 323 = 40 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 361 = 40 + 321 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 321 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win9.lo win9.hi 1 (win9.ones 7) = true := by
  change rowCheck 3301 3375 1 ⟨180, 245, 78, 77, 35, 7, 20918⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Window 9, o8
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1342, 1386, 1430, 1474, 1518, 1562, 1606, 1650, 1694, 1737, 1779, 1820, 1860, 1899, 1937, 1974, 2010, 2045, 2079, 2112, 2144, 2175, 2205, 2234, 2262, 2289, 2315, 2340, 2364, 2387, 2409, 2430, 2450, 2469, 2487, 2504, 2520, 2535, 2549, 2562, 2574, 2585, 2595, 2604, 2612, 2619, 2625, 2630, 2634, 2637, 2639]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956, 991, 1026, 1062, 1098, 1135, 1172, 1210, 1248, 1287, 1326, 1366, 1406, 1447, 1488, 1530, 1572, 1615, 1658, 1702, 1746, 1791, 1836, 1882, 1928, 1975, 2022, 2070, 2118, 2167, 2216, 2266, 2316, 2367, 2418, 2470, 2522, 2575, 2628]
private theorem hMF_o8 : cFastB 102 102 43 422 102 102 = 2640 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2640 = 51 := by decide +kernel
private theorem hML_o8 : buildCMid 102 102 43 422 (nmin (320 + 1) 102) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 12 2640 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 320 102 102 43 = (712800, 131615660, 46629220) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 235 102 102 43 80 241 0 = 1212338 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 235 102 102 43 80 161 1212338 = 10288144 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 235 102 102 43 80 81 10288144 = 34217105 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 235 102 102 43 80 1 34217105 = 48513889 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 235 102 102 43 1 0 48513889 = 48514124 := by decide +kernel
private theorem hTR_o8 : triRankFastB 235 320 102 102 43 = 48514124 := by
  apply triRankFastB_of_chunk
  rw [show 320 + 1 = 80 + 241 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 241 = 80 + 161 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 161 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  exact hTR_o8_4
private theorem hPK_o8_0 : pluckerChunk 320 102 102 43 422 12 51 cML_o8 rIL_o8 2640 40 484 0 0 = (1728251, 27644608) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 320 102 102 43 422 12 51 cML_o8 rIL_o8 2640 40 444 1728251 27644608 = (12273391, 238036538) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 320 102 102 43 422 12 51 cML_o8 rIL_o8 2640 40 404 12273391 238036538 = (35527648, 862390643) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 320 102 102 43 422 12 51 cML_o8 rIL_o8 2640 40 364 35527648 862390643 = (58458926, 2067956844) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 320 102 102 43 422 12 51 cML_o8 rIL_o8 2640 40 324 58458926 2067956844 = (77357747, 3775355456) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 320 102 102 43 422 12 51 cML_o8 rIL_o8 2640 40 284 77357747 3775355456 = (92033387, 5685161256) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 320 102 102 43 422 12 51 cML_o8 rIL_o8 2640 40 244 92033387 5685161256 = (102485027, 7459578256) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 320 102 102 43 422 12 51 cML_o8 rIL_o8 2640 40 204 102485027 7459578256 = (108713963, 8760982829) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 320 102 102 43 422 12 51 cML_o8 rIL_o8 2640 40 164 108713963 8760982829 = (111072013, 9343483343) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 320 102 102 43 422 12 51 cML_o8 rIL_o8 2640 40 124 111072013 9343483343 = (111301163, 9408302560) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 320 102 102 43 422 12 51 cML_o8 rIL_o8 2640 40 84 111301163 9408302560 = (111301163, 9408302560) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 320 102 102 43 422 12 51 cML_o8 rIL_o8 2640 40 44 111301163 9408302560 = (111301163, 9408302560) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 320 102 102 43 422 12 51 cML_o8 rIL_o8 2640 40 4 111301163 9408302560 = (111301163, 9408302560) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 320 102 102 43 422 12 51 cML_o8 rIL_o8 2640 4 0 111301163 9408302560 = (111301163, 9408302560) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 320 102 102 43 422 12 = (111301163, 9408302560) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 102 + 422 = 40 + 484 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 484 = 40 + 444 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 444 = 40 + 404 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 404 = 40 + 364 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 364 = 40 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 324 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  exact hPK_o8_13
private theorem row_o8_ok : rowCheck win9.lo win9.hi 1 (win9.ones 8) = true := by
  change rowCheck 3301 3375 1 ⟨235, 320, 102, 102, 43, 12, 47245⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Window 9, h0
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
private theorem row_h0_ok : rowCheck win9.lo win9.hi 2 (win9.h0) = true := by
  change rowCheck 3301 3375 2 ⟨33, 45, 13, 13, 5, 1, 75⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Window 9, h1
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585]
private theorem hMF_h1 : cFastB 47 46 21 194 46 47 = 593 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 593 = 24 := by decide +kernel
private theorem hML_h1 : buildCMid 47 46 21 194 (nmin (147 + 1) 46) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 14 593 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 147 47 46 21 = (73852, 6264724, 2229221) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 108 47 46 21 80 68 0 = 633744 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 108 47 46 21 68 0 633744 = 2321382 := by decide +kernel
private theorem hTR_h1 : triRankFastB 108 147 47 46 21 = 2321382 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 147 47 46 21 194 14 24 cML_h1 rIL_h1 593 40 201 0 0 = (687001, 12386785) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 147 47 46 21 194 14 24 cML_h1 rIL_h1 593 40 161 687001 12386785 = (2808785, 80404489) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 147 47 46 21 194 14 24 cML_h1 rIL_h1 593 40 121 2808785 80404489 = (4058725, 167555869) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 147 47 46 21 194 14 24 cML_h1 rIL_h1 593 40 81 4058725 167555869 = (4392079, 202559294) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 147 47 46 21 194 14 24 cML_h1 rIL_h1 593 40 41 4392079 202559294 = (4392455, 202612199) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 147 47 46 21 194 14 24 cML_h1 rIL_h1 593 40 1 4392455 202612199 = (4392455, 202612199) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 147 47 46 21 194 14 24 cML_h1 rIL_h1 593 1 0 4392455 202612199 = (4392455, 202612199) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 147 47 46 21 194 14 = (4392455, 202612199) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 47 + 194 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win9.lo win9.hi 2 (win9.h1) = true := by
  change rowCheck 3301 3375 2 ⟨108, 147, 47, 46, 21, 14, 149⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win9_ok : windowCheck win9 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
