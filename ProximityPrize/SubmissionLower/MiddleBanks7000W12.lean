import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win12.o0: S=106, D=144, w=45, t=45, u=20, g=0, A=58406
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543, 545]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529]
private theorem hMF_o0 : cFastB 45 45 20 189 45 45 = 546 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 546 = 23 := by decide +kernel
private theorem hML_o0 : buildCMid 45 45 20 189 (nmin (144 + 1) 45) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 546 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 144 45 45 20 = (66885, 5542810, 1934380) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 106 45 45 20 80 65 0 = 595365 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 106 45 45 20 65 0 595365 = 2076855 := by decide +kernel
private theorem hTR_o0 : triRankFastB 106 144 45 45 20 = 2076855 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 144 45 45 20 189 0 23 cML_o0 rIL_o0 546 40 194 0 0 = (752451, 3028800) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 144 45 45 20 189 0 23 cML_o0 rIL_o0 546 40 154 752451 3028800 = (3088442, 35169181) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 144 45 45 20 189 0 23 cML_o0 rIL_o0 546 40 114 3088442 35169181 = (4707947, 110260201) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 144 45 45 20 189 0 23 cML_o0 rIL_o0 546 40 74 4707947 110260201 = (5455863, 173138167) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 144 45 45 20 189 0 23 cML_o0 rIL_o0 546 40 34 5455863 173138167 = (5541973, 183079846) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 144 45 45 20 189 0 23 cML_o0 rIL_o0 546 34 0 5541973 183079846 = (5541973, 183079846) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 144 45 45 20 189 0 = (5541973, 183079846) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 45 + 189 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win12.lo win12.hi 1 (win12.ones 0) = true := by
  change rowCheck 3091 3250 1 ⟨106, 144, 45, 45, 20, 0, 58406⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win12.o1: S=120, D=163, w=51, t=51, u=23, g=1, A=46198
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673]
private theorem hMF_o1 : cFastB 51 51 23 214 51 51 = 696 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 696 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 51 51 23 214 (nmin (163 + 1) 51) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 696 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 163 51 51 23 = (96396, 9044288, 3166032) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 120 51 51 23 80 84 0 = 665666 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 120 51 51 23 80 4 665666 = 3382428 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 120 51 51 23 4 0 3382428 = 3384783 := by decide +kernel
private theorem hTR_o1 : triRankFastB 120 163 51 51 23 = 3384783 := by
  apply triRankFastB_of_chunk
  rw [show 163 + 1 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 163 51 51 23 214 1 26 cML_o1 rIL_o1 696 40 225 0 0 = (859551, 4313853) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 163 51 51 23 214 1 26 cML_o1 rIL_o1 696 40 185 859551 4313853 = (4171583, 47214903) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 163 51 51 23 214 1 26 cML_o1 rIL_o1 696 40 145 4171583 47214903 = (6796186, 159265560) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 163 51 51 23 214 1 26 cML_o1 rIL_o1 696 40 105 6796186 159265560 = (8310706, 282458720) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 163 51 51 23 214 1 26 cML_o1 rIL_o1 696 40 65 8310706 282458720 = (8768132, 335890130) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 163 51 51 23 214 1 26 cML_o1 rIL_o1 696 40 25 8768132 335890130 = (8775075, 336921560) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 163 51 51 23 214 1 26 cML_o1 rIL_o1 696 25 0 8775075 336921560 = (8775075, 336921560) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 163 51 51 23 214 1 = (8775075, 336921560) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 51 + 214 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win12.lo win12.hi 1 (win12.ones 1) = true := by
  change rowCheck 3091 3250 1 ⟨120, 163, 51, 51, 23, 1, 46198⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win12.o2: S=135, D=183, w=57, t=57, u=26, g=2, A=23288
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861]
private theorem hMF_o2 : cFastB 57 57 26 240 57 57 = 864 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_o2 : buildCMid 57 57 26 240 (nmin (183 + 1) 57) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 864 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 183 57 57 26 = (134352, 14144688, 4940118) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 135 57 57 26 80 104 0 = 733260 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 135 57 57 26 80 24 733260 = 5015337 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 135 57 57 26 24 0 5015337 = 5321487 := by decide +kernel
private theorem hTR_o2 : triRankFastB 135 183 57 57 26 = 5321487 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 183 57 57 26 240 2 29 cML_o2 rIL_o2 864 40 257 0 0 = (972601, 5848645) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 183 57 57 26 240 2 29 cML_o2 rIL_o2 864 40 217 972601 5848645 = (5388674, 61234981) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 183 57 57 26 240 2 29 cML_o2 rIL_o2 864 40 177 5388674 61234981 = (9373564, 216789326) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 183 57 57 26 240 2 29 cML_o2 rIL_o2 864 40 137 9373564 216789326 = (11992164, 420325686) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 183 57 57 26 240 2 29 cML_o2 rIL_o2 864 40 97 11992164 420325686 = (13233449, 563796920) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 183 57 57 26 240 2 29 cML_o2 rIL_o2 864 40 57 13233449 563796920 = (13414655, 590666059) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 183 57 57 26 240 2 29 cML_o2 rIL_o2 864 40 17 13414655 590666059 = (13414655, 590666059) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 183 57 57 26 240 2 29 cML_o2 rIL_o2 864 17 0 13414655 590666059 = (13414655, 590666059) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 183 57 57 26 240 2 = (13414655, 590666059) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 57 + 240 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win12.lo win12.hi 1 (win12.ones 2) = true := by
  change rowCheck 3091 3250 1 ⟨135, 183, 57, 57, 26, 2, 23288⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win12.o3: S=148, D=201, w=65, t=65, u=30, g=3, A=5335
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104]
private theorem hMF_o3 : cFastB 65 65 30 266 65 65 = 1116 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem hML_o3 : buildCMid 65 65 30 266 (nmin (201 + 1) 65) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1116 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 201 65 65 30 = (189162, 21979806, 7934760) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 148 65 65 30 80 122 0 = 875242 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 148 65 65 30 80 42 875242 = 6618351 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 148 65 65 30 42 0 6618351 = 8133831 := by decide +kernel
private theorem hTR_o3 : triRankFastB 148 201 65 65 30 = 8133831 := by
  apply triRankFastB_of_chunk
  rw [show 201 + 1 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 201 65 65 30 266 3 33 cML_o3 rIL_o3 1116 40 291 0 0 = (1073751, 7526559) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 201 65 65 30 266 3 33 cML_o3 rIL_o3 1116 40 251 1073751 7526559 = (6733711, 76111185) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 201 65 65 30 266 3 33 cML_o3 rIL_o3 1116 40 211 6733711 76111185 = (12758054, 279559180) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 201 65 65 30 266 3 33 cML_o3 rIL_o3 1116 40 171 12758054 279559180 = (17067533, 587071424) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 201 65 65 30 266 3 33 cML_o3 rIL_o3 1116 40 131 17067533 587071424 = (19591414, 865258917) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 201 65 65 30 266 3 33 cML_o3 rIL_o3 1116 40 91 19591414 865258917 = (20432784, 988518833) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 201 65 65 30 266 3 33 cML_o3 rIL_o3 1116 40 51 20432784 988518833 = (20465097, 994302468) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 201 65 65 30 266 3 33 cML_o3 rIL_o3 1116 40 11 20465097 994302468 = (20465097, 994302468) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 201 65 65 30 266 3 33 cML_o3 rIL_o3 1116 11 0 20465097 994302468 = (20465097, 994302468) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 201 65 65 30 266 3 = (20465097, 994302468) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 65 + 266 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win12.lo win12.hi 1 (win12.ones 3) = true := by
  change rowCheck 3091 3250 1 ⟨148, 201, 65, 65, 30, 3, 5335⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win12.o4: S=170, D=230, w=73, t=73, u=34, g=4, A=2888
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 839, 872, 904, 935, 965, 994, 1022, 1049, 1075, 1100, 1124, 1147, 1169, 1190, 1210, 1229, 1247, 1264, 1280, 1295, 1309, 1322, 1334, 1345, 1355, 1364, 1372, 1379, 1385, 1390, 1394, 1397, 1399]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376]
private theorem hMF_o4 : cFastB 73 73 34 303 73 73 = 1400 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1400 = 37 := by decide +kernel
private theorem hML_o4 : buildCMid 73 73 34 303 (nmin (230 + 1) 73) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1400 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 230 73 73 34 = (272300, 36119300, 12849970) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 170 73 73 34 80 151 0 = 955110 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 170 73 73 34 80 71 955110 = 7748360 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 170 73 73 34 71 0 7748360 = 13552455 := by decide +kernel
private theorem hTR_o4 : triRankFastB 170 230 73 73 34 = 13552455 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 80 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 151 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 230 73 73 34 303 4 37 cML_o4 rIL_o4 1400 40 336 0 0 = (1240351, 9928602) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 230 73 73 34 303 4 37 cML_o4 rIL_o4 1400 40 296 1240351 9928602 = (8424441, 97977584) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 230 73 73 34 303 4 37 cML_o4 rIL_o4 1400 40 256 8424441 97977584 = (17648307, 369132518) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 230 73 73 34 303 4 37 cML_o4 rIL_o4 1400 40 216 17648307 369132518 = (24833976, 835975262) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 230 73 73 34 303 4 37 cML_o4 rIL_o4 1400 40 176 24833976 835975262 = (29781456, 1352326142) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 230 73 73 34 303 4 37 cML_o4 rIL_o4 1400 40 136 29781456 1352326142 = (32491007, 1739538746) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 230 73 73 34 303 4 37 cML_o4 rIL_o4 1400 40 96 32491007 1739538746 = (33237957, 1873020011) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 230 73 73 34 303 4 37 cML_o4 rIL_o4 1400 40 56 33237957 1873020011 = (33250116, 1875609226) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 230 73 73 34 303 4 37 cML_o4 rIL_o4 1400 40 16 33250116 1875609226 = (33250116, 1875609226) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 230 73 73 34 303 4 37 cML_o4 rIL_o4 1400 16 0 33250116 1875609226 = (33250116, 1875609226) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 230 73 73 34 303 4 = (33250116, 1875609226) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 73 + 303 = 40 + 336 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 336 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win12.lo win12.hi 1 (win12.ones 4) = true := by
  change rowCheck 3091 3250 1 ⟨170, 230, 73, 73, 34, 4, 2888⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win12.o5: S=180, D=244, w=79, t=79, u=37, g=5, A=3095
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 968, 1004, 1039, 1073, 1106, 1138, 1169, 1199, 1228, 1256, 1283, 1309, 1334, 1358, 1381, 1403, 1424, 1444, 1463, 1481, 1498, 1514, 1529, 1543, 1556, 1568, 1579, 1589, 1598, 1606, 1613, 1619, 1624, 1628, 1631, 1633]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595]
private theorem hMF_o5 : cFastB 79 79 37 323 79 79 = 1634 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1634 = 40 := by decide +kernel
private theorem hML_o5 : buildCMid 79 79 37 323 (nmin (244 + 1) 79) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1634 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 244 79 79 37 = (335787, 47373745, 17149457) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 180 79 79 37 80 165 0 = 1061635 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 180 79 79 37 80 85 1061635 = 8565620 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 180 79 79 37 80 5 8565620 = 17575020 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 180 79 79 37 5 0 17575020 = 17581215 := by decide +kernel
private theorem hTR_o5 : triRankFastB 180 244 79 79 37 = 17581215 := by
  apply triRankFastB_of_chunk
  rw [show 244 + 1 = 80 + 165 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 165 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 244 79 79 37 323 5 40 cML_o5 rIL_o5 1634 40 362 0 0 = (1317701, 11863010) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 244 79 79 37 323 5 40 cML_o5 rIL_o5 1634 40 322 1317701 11863010 = (9158814, 113847895) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 244 79 79 37 323 5 40 cML_o5 rIL_o5 1634 40 282 9158814 113847895 = (20812033, 428739395) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 244 79 79 37 323 5 40 cML_o5 rIL_o5 1634 40 242 20812033 428739395 = (30206318, 999167293) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 244 79 79 37 323 5 40 cML_o5 rIL_o5 1634 40 202 30206318 999167293 = (36996638, 1678773593) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 244 79 79 37 323 5 40 cML_o5 rIL_o5 1634 40 162 36996638 1678773593 = (41172558, 2259770293) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 244 79 79 37 323 5 40 cML_o5 rIL_o5 1634 40 122 41172558 2259770293 = (42844643, 2554729231) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 244 79 79 37 323 5 40 cML_o5 rIL_o5 1634 40 82 42844643 2554729231 = (43011268, 2589724161) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 244 79 79 37 323 5 40 cML_o5 rIL_o5 1634 40 42 43011268 2589724161 = (43011268, 2589724161) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 244 79 79 37 323 5 40 cML_o5 rIL_o5 1634 40 2 43011268 2589724161 = (43011268, 2589724161) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 244 79 79 37 323 5 40 cML_o5 rIL_o5 1634 2 0 43011268 2589724161 = (43011268, 2589724161) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 244 79 79 37 323 5 = (43011268, 2589724161) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 79 + 323 = 40 + 362 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 362 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win12.lo win12.hi 1 (win12.ones 5) = true := by
  change rowCheck 3091 3250 1 ⟨180, 244, 79, 79, 37, 5, 3095⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win12.o6: S=180, D=245, w=78, t=78, u=36, g=6, A=51512
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 961, 996, 1030, 1063, 1095, 1126, 1156, 1185, 1213, 1240, 1266, 1291, 1315, 1338, 1360, 1381, 1401, 1420, 1438, 1455, 1471, 1486, 1500, 1513, 1525, 1536, 1546, 1555, 1563, 1570, 1576, 1581, 1585, 1588, 1590]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577]
private theorem hMF_o6 : cFastB 78 78 36 323 78 78 = 1591 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1591 = 39 := by decide +kernel
private theorem hML_o6 : buildCMid 78 78 36 323 (nmin (245 + 1) 78) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1591 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 245 78 78 36 = (329337, 46552660, 16599569) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 180 78 78 36 80 166 0 = 977737 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 180 78 78 36 80 86 977737 = 8162678 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 180 78 78 36 80 6 8162678 = 17189688 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 180 78 78 36 6 0 17189688 = 17199558 := by decide +kernel
private theorem hTR_o6 : triRankFastB 180 245 78 78 36 = 17199558 := by
  apply triRankFastB_of_chunk
  rw [show 245 + 1 = 80 + 166 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 166 = 80 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 86 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 245 78 78 36 323 6 39 cML_o6 rIL_o6 1591 40 361 0 0 = (1317701, 13180711) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 245 78 78 36 323 6 39 cML_o6 rIL_o6 1591 40 321 1317701 13180711 = (9147602, 123002246) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 245 78 78 36 323 6 39 cML_o6 rIL_o6 1591 40 281 9147602 123002246 = (20443007, 453561575) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 245 78 78 36 323 6 39 cML_o6 rIL_o6 1591 40 241 20443007 453561575 = (29471633, 1032229998) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 245 78 78 36 323 6 39 cML_o6 rIL_o6 1591 40 201 29471633 1032229998 = (35959813, 1704175078) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 245 78 78 36 323 6 39 cML_o6 rIL_o6 1591 40 161 35959813 1704175078 = (39902393, 2266411358) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 245 78 78 36 323 6 39 cML_o6 rIL_o6 1591 40 121 39902393 2266411358 = (41417078, 2538750809) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 245 78 78 36 323 6 39 cML_o6 rIL_o6 1591 40 81 41417078 2538750809 = (41543946, 2565818005) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 245 78 78 36 323 6 39 cML_o6 rIL_o6 1591 40 41 41543946 2565818005 = (41543946, 2565818005) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 245 78 78 36 323 6 39 cML_o6 rIL_o6 1591 40 1 41543946 2565818005 = (41543946, 2565818005) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 245 78 78 36 323 6 39 cML_o6 rIL_o6 1591 1 0 41543946 2565818005 = (41543946, 2565818005) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 245 78 78 36 323 6 = (41543946, 2565818005) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 78 + 323 = 40 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 361 = 40 + 321 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 321 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win12.lo win12.hi 1 (win12.ones 6) = true := by
  change rowCheck 3091 3250 1 ⟨180, 245, 78, 78, 36, 6, 51512⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win12.o7: S=194, D=264, w=83, t=83, u=38, g=7, A=33237
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1091, 1128, 1164, 1199, 1233, 1266, 1298, 1329, 1359, 1388, 1416, 1443, 1469, 1494, 1518, 1541, 1563, 1584, 1604, 1623, 1641, 1658, 1674, 1689, 1703, 1716, 1728, 1739, 1749, 1758, 1766, 1773, 1779, 1784, 1788, 1791, 1793]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765]
private theorem hMF_o7 : cFastB 83 83 38 347 83 83 = 1794 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1794 = 42 := by decide +kernel
private theorem hML_o7 : buildCMid 83 83 38 347 (nmin (264 + 1) 83) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1794 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 264 83 83 38 = (400959, 60974771, 21506407) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 194 83 83 38 80 185 0 = 997330 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 194 83 83 38 80 105 997330 = 8533060 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 194 83 83 38 80 25 8533060 = 22102655 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 194 83 83 38 25 0 22102655 = 22617455 := by decide +kernel
private theorem hTR_o7 : triRankFastB 194 264 83 83 38 = 22617455 := by
  apply triRankFastB_of_chunk
  rw [show 264 + 1 = 80 + 185 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 185 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 264 83 83 38 347 7 42 cML_o7 rIL_o7 1794 40 390 0 0 = (1424801, 15673614) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 264 83 83 38 347 7 42 cML_o7 rIL_o7 1794 40 350 1424801 15673614 = (9972614, 143779836) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 264 83 83 38 347 7 42 cML_o7 rIL_o7 1794 40 310 9972614 143779836 = (23977798, 531427061) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 264 83 83 38 347 7 42 cML_o7 rIL_o7 1794 40 270 23977798 531427061 = (35579804, 1238746501) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 264 83 83 38 347 7 42 cML_o7 rIL_o7 1794 40 230 35579804 1238746501 = (44327924, 2116759121) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 264 83 83 38 347 7 42 cML_o7 rIL_o7 1794 40 190 44327924 2116759121 = (50205644, 2938270941) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 264 83 83 38 347 7 42 cML_o7 rIL_o7 1794 40 150 50205644 2938270941 = (53228074, 3476663380) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 264 83 83 38 347 7 42 cML_o7 rIL_o7 1794 40 110 53228074 3476663380 = (53939434, 3628913552) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 264 83 83 38 347 7 42 cML_o7 rIL_o7 1794 40 70 53939434 3628913552 = (53944010, 3630061235) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 264 83 83 38 347 7 42 cML_o7 rIL_o7 1794 40 30 53944010 3630061235 = (53944010, 3630061235) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 264 83 83 38 347 7 42 cML_o7 rIL_o7 1794 30 0 53944010 3630061235 = (53944010, 3630061235) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 264 83 83 38 347 7 = (53944010, 3630061235) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 83 + 347 = 40 + 390 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 390 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win12.lo win12.hi 1 (win12.ones 7) = true := by
  change rowCheck 3091 3250 1 ⟨194, 264, 83, 83, 38, 7, 33237⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win12.o8: S=205, D=278, w=90, t=90, u=39, g=8, A=39805
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1100, 1140, 1180, 1220, 1260, 1300, 1339, 1377, 1414, 1450, 1485, 1519, 1552, 1584, 1615, 1645, 1674, 1702, 1729, 1755, 1780, 1804, 1827, 1849, 1870, 1890, 1909, 1927, 1944, 1960, 1975, 1989, 2002, 2014, 2025, 2035, 2044, 2052, 2059, 2065, 2070, 2074, 2077, 2079]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054]
private theorem hMF_o8 : cFastB 90 90 39 368 90 90 = 2080 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2080 = 45 := by decide +kernel
private theorem hML_o8 : buildCMid 90 90 39 368 (nmin (278 + 1) 90) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2080 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 278 90 90 39 = (486720, 78232440, 28153320) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 205 90 90 39 80 199 0 = 1178259 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 205 90 90 39 80 119 1178259 = 9612154 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 205 90 90 39 80 39 9612154 = 27112634 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 205 90 90 39 39 0 27112634 = 28994124 := by decide +kernel
private theorem hTR_o8 : triRankFastB 205 278 90 90 39 = 28994124 := by
  apply triRankFastB_of_chunk
  rw [show 278 + 1 = 80 + 199 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 199 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 278 90 90 39 368 8 45 cML_o8 rIL_o8 2080 40 418 0 0 = (1502151, 18024522) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 278 90 90 39 368 8 45 cML_o8 rIL_o8 2080 40 378 1502151 18024522 = (10559591, 162723392) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 278 90 90 39 368 8 45 cML_o8 rIL_o8 2080 40 338 10559591 162723392 = (27471795, 601196931) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 278 90 90 39 368 8 45 cML_o8 rIL_o8 2080 40 298 27471795 601196931 = (42212465, 1429225701) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 278 90 90 39 368 8 45 cML_o8 rIL_o8 2080 40 258 42212465 1429225701 = (53683865, 2519768701) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 278 90 90 39 368 8 45 cML_o8 rIL_o8 2080 40 218 53683865 2519768701 = (61827265, 3616151701) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 278 90 90 39 368 8 45 cML_o8 rIL_o8 2080 40 178 61827265 3616151701 = (66643290, 4452256949) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 278 90 90 39 368 8 45 cML_o8 rIL_o8 2080 40 138 66643290 4452256949 = (68397280, 4822409571) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 278 90 90 39 368 8 45 cML_o8 rIL_o8 2080 40 98 68397280 4822409571 = (68532870, 4855721557) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 278 90 90 39 368 8 45 cML_o8 rIL_o8 2080 40 58 68532870 4855721557 = (68532870, 4855721557) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 278 90 90 39 368 8 45 cML_o8 rIL_o8 2080 40 18 68532870 4855721557 = (68532870, 4855721557) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 278 90 90 39 368 8 45 cML_o8 rIL_o8 2080 18 0 68532870 4855721557 = (68532870, 4855721557) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 278 90 90 39 368 8 = (68532870, 4855721557) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 90 + 368 = 40 + 418 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 418 = 40 + 378 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 378 = 40 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 338 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win12.lo win12.hi 1 (win12.ones 8) = true := by
  change rowCheck 3091 3250 1 ⟨205, 278, 90, 90, 39, 8, 39805⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win12.o9: S=152, D=206, w=67, t=67, u=31, g=1, A=796
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 719, 749, 778, 806, 833, 859, 884, 908, 931, 953, 974, 994, 1013, 1031, 1048, 1064, 1079, 1093, 1106, 1118, 1129, 1139, 1148, 1156, 1163, 1169, 1174, 1178, 1181, 1183]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153]
private theorem hMF_o9 : cFastB 67 67 31 273 67 67 = 1184 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1184 = 34 := by decide +kernel
private theorem hML_o9 : buildCMid 67 67 31 273 (nmin (206 + 1) 67) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1184 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 206 67 67 31 = (205424, 24481568, 8883248) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 152 67 67 31 80 127 0 = 921220 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 152 67 67 31 80 47 921220 = 7020380 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 152 67 67 31 47 0 7020380 = 9086925 := by decide +kernel
private theorem hTR_o9 : triRankFastB 152 206 67 67 31 = 9086925 := by
  apply triRankFastB_of_chunk
  rw [show 206 + 1 = 80 + 127 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 127 = 80 + 47 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 206 67 67 31 273 1 34 cML_o9 rIL_o9 1184 40 300 0 0 = (1115401, 5586180) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 206 67 67 31 273 1 34 cML_o9 rIL_o9 1184 40 260 1115401 5586180 = (7176383, 64287411) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 206 67 67 31 273 1 34 cML_o9 rIL_o9 1184 40 220 7176383 64287411 = (14038259, 256864280) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 206 67 67 31 273 1 34 cML_o9 rIL_o9 1184 40 180 14038259 256864280 = (19155178, 584089716) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 206 67 67 31 273 1 34 cML_o9 rIL_o9 1184 40 140 19155178 584089716 = (22378178, 916205916) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 206 67 67 31 273 1 34 cML_o9 rIL_o9 1184 40 100 22378178 916205916 = (23748207, 1108441936) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 206 67 67 31 273 1 34 cML_o9 rIL_o9 1184 40 60 23748207 1108441936 = (23898652, 1134469336) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 206 67 67 31 273 1 34 cML_o9 rIL_o9 1184 40 20 23898652 1134469336 = (23898652, 1134469336) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 206 67 67 31 273 1 34 cML_o9 rIL_o9 1184 20 0 23898652 1134469336 = (23898652, 1134469336) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 206 67 67 31 273 1 = (23898652, 1134469336) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 67 + 273 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win12.lo win12.hi 1 (win12.ones 9) = true := by
  change rowCheck 3091 3250 1 ⟨152, 206, 67, 67, 31, 1, 796⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win12.h0: S=36, D=49, w=14, t=14, u=6, g=1, A=75
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_h0 : cFastB 14 14 6 63 14 14 = 63 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 14 14 6 63 (nmin (49 + 1) 14) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 63 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 49 14 14 6 = (2709, 75516, 24010) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 36 14 14 6 50 0 0 = 29393 := by decide +kernel
private theorem hTR_h0 : triRankFastB 36 49 14 14 6 = 29393 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 49 14 14 6 63 1 7 cML_h0 rIL_h0 63 40 37 0 0 = (60484, 620645) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 49 14 14 6 63 1 7 cML_h0 rIL_h0 63 37 0 60484 620645 = (69177, 903569) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 49 14 14 6 63 1 = (69177, 903569) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 14 + 63 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win12.lo win12.hi 2 (win12.h0) = true := by
  change rowCheck 3091 3250 2 ⟨36, 49, 14, 14, 6, 1, 75⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win12.h1: S=101, D=137, w=43, t=43, u=19, g=13, A=153
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 329, 347, 364, 380, 395, 409, 422, 434, 445, 455, 464, 472, 479, 485, 490, 494, 497, 499]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483]
private theorem hMF_h1 : cFastB 43 43 19 180 43 43 = 500 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 500 = 22 := by decide +kernel
private theorem hML_h1 : buildCMid 43 43 19 180 (nmin (137 + 1) 43) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 13 500 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 137 43 43 19 = (58250, 4595000, 1608180) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 101 43 43 19 80 58 0 = 578134 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 101 43 43 19 58 0 578134 = 1726384 := by decide +kernel
private theorem hTR_h1 : triRankFastB 101 137 43 43 19 = 1726384 := by
  apply triRankFastB_of_chunk
  rw [show 137 + 1 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 137 43 43 19 180 13 22 cML_h1 rIL_h1 500 40 183 0 0 = (633451, 10790883) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 137 43 43 19 180 13 22 cML_h1 rIL_h1 500 40 143 633451 10790883 = (2258668, 65278446) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 137 43 43 19 180 13 22 cML_h1 rIL_h1 500 40 103 2258668 65278446 = (3099508, 125598086) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 137 43 43 19 180 13 22 cML_h1 rIL_h1 500 40 63 3099508 125598086 = (3232776, 139534848) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 137 43 43 19 180 13 22 cML_h1 rIL_h1 500 40 23 3232776 139534848 = (3232776, 139534848) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 137 43 43 19 180 13 22 cML_h1 rIL_h1 500 23 0 3232776 139534848 = (3232776, 139534848) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 137 43 43 19 180 13 = (3232776, 139534848) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 43 + 180 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win12.lo win12.hi 2 (win12.h1) = true := by
  change rowCheck 3091 3250 2 ⟨101, 137, 43, 43, 19, 13, 153⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win12_ok : windowCheck win12 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
