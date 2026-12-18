import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win7.o0: S=106, D=144, w=45, t=45, u=20, g=0, A=33534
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
private theorem row_o0_ok : rowCheck win7.lo win7.hi 1 (win7.ones 0) = true := by
  change rowCheck 1801 2050 1 ⟨106, 144, 45, 45, 20, 0, 33534⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win7.o1: S=114, D=155, w=49, t=49, u=22, g=1, A=19556
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 413, 434, 454, 473, 491, 508, 524, 539, 553, 566, 578, 589, 599, 608, 616, 623, 629, 634, 638, 641, 643]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622]
private theorem hMF_o1 : cFastB 49 49 22 204 49 49 = 644 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 644 = 25 := by decide +kernel
private theorem hML_o1 : buildCMid 49 49 22 204 (nmin (155 + 1) 49) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 644 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 155 49 49 22 = (84686, 7565390, 2669840) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 114 49 49 22 80 76 0 = 650884 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 114 49 49 22 76 0 650884 = 2817303 := by decide +kernel
private theorem hTR_o1 : triRankFastB 114 155 49 49 22 = 2817303 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 155 49 49 22 204 1 25 cML_o1 rIL_o1 644 40 213 0 0 = (811951, 4077141) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 155 49 49 22 204 1 25 cML_o1 rIL_o1 644 40 173 811951 4077141 = (3731304, 43981988) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 155 49 49 22 204 1 25 cML_o1 rIL_o1 644 40 133 3731304 43981988 = (5921233, 142027188) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 155 49 49 22 204 1 25 cML_o1 rIL_o1 644 40 93 5921233 142027188 = (7082299, 238554064) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 155 49 49 22 204 1 25 cML_o1 rIL_o1 644 40 53 7082299 238554064 = (7329489, 267425796) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 155 49 49 22 204 1 25 cML_o1 rIL_o1 644 40 13 7329489 267425796 = (7329511, 267429153) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 155 49 49 22 204 1 25 cML_o1 rIL_o1 644 13 0 7329511 267429153 = (7329511, 267429153) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 155 49 49 22 204 1 = (7329511, 267429153) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 49 + 204 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win7.lo win7.hi 1 (win7.ones 1) = true := by
  change rowCheck 1801 2050 1 ⟨114, 155, 49, 49, 22, 1, 19556⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win7.o2: S=122, D=166, w=53, t=53, u=24, g=2, A=11258
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747]
private theorem hMF_o2 : cFastB 53 53 24 219 53 53 = 750 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 53 53 24 219 (nmin (166 + 1) 53) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 750 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 166 53 53 24 = (105375, 10094750, 3596450) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 122 53 53 24 80 87 0 = 706242 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 122 53 53 24 80 7 706242 = 3729346 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 122 53 53 24 7 0 3729346 = 3739216 := by decide +kernel
private theorem hTR_o2 : triRankFastB 122 166 53 53 24 = 3739216 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 166 53 53 24 219 2 27 cML_o2 rIL_o2 750 40 232 0 0 = (871451, 5244482) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 166 53 53 24 219 2 27 cML_o2 rIL_o2 750 40 192 871451 5244482 = (4414385, 53716423) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 166 53 53 24 219 2 27 cML_o2 rIL_o2 750 40 152 4414385 53716423 = (7293643, 177656386) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 166 53 53 24 219 2 27 cML_o2 rIL_o2 750 40 112 7293643 177656386 = (8977603, 315268526) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 166 53 53 24 219 2 27 cML_o2 rIL_o2 750 40 72 8977603 315268526 = (9514179, 378334894) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 166 53 53 24 219 2 27 cML_o2 rIL_o2 750 40 32 9514179 378334894 = (9526198, 380128237) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 166 53 53 24 219 2 27 cML_o2 rIL_o2 750 32 0 9526198 380128237 = (9526198, 380128237) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 166 53 53 24 219 2 = (9526198, 380128237) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 53 + 219 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win7.lo win7.hi 1 (win7.ones 2) = true := by
  change rowCheck 1801 2050 1 ⟨122, 166, 53, 53, 24, 2, 11258⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win7.o3: S=139, D=188, w=60, t=60, u=26, g=3, A=1910
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 620, 645, 669, 692, 714, 735, 755, 774, 792, 809, 825, 840, 854, 867, 879, 890, 900, 909, 917, 924, 930, 935, 939, 942, 944]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943]
private theorem hMF_o3 : cFastB 60 60 26 248 60 60 = 945 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 945 = 30 := by decide +kernel
private theorem hML_o3 : buildCMid 60 60 26 248 (nmin (188 + 1) 60) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 945 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 188 60 60 26 = (150255, 16300935, 5786361) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 139 60 60 26 80 109 0 = 803392 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 139 60 60 26 80 29 803392 = 5589719 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 139 60 60 26 29 0 5589719 = 6119684 := by decide +kernel
private theorem hTR_o3 : triRankFastB 139 188 60 60 26 = 6119684 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 188 60 60 26 248 3 30 cML_o3 rIL_o3 945 40 268 0 0 = (996401, 6987202) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 188 60 60 26 248 3 30 cML_o3 rIL_o3 945 40 228 996401 6987202 = (5769628, 69709294) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 188 60 60 26 248 3 30 cML_o3 rIL_o3 945 40 188 5769628 69709294 = (10283099, 243726314) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 188 60 60 26 248 3 30 cML_o3 rIL_o3 945 40 148 10283099 243726314 = (13309359, 476999394) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 188 60 60 26 248 3 30 cML_o3 rIL_o3 945 40 108 13309359 476999394 = (14826068, 651824398) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 188 60 60 26 248 3 30 cML_o3 rIL_o3 945 40 68 14826068 651824398 = (15104968, 693373618) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 188 60 60 26 248 3 30 cML_o3 rIL_o3 945 40 28 15104968 693373618 = (15104968, 693373618) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 188 60 60 26 248 3 30 cML_o3 rIL_o3 945 28 0 15104968 693373618 = (15104968, 693373618) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 188 60 60 26 248 3 = (15104968, 693373618) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 60 + 248 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win7.lo win7.hi 1 (win7.ones 3) = true := by
  change rowCheck 1801 2050 1 ⟨139, 188, 60, 60, 26, 3, 1910⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win7.o4: S=163, D=221, w=71, t=70, u=31, g=4, A=810
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 752, 784, 816, 847, 877, 906, 934, 961, 987, 1012, 1036, 1059, 1081, 1102, 1122, 1141, 1159, 1176, 1192, 1207, 1221, 1234, 1246, 1257, 1267, 1276, 1284, 1291, 1297, 1302, 1306, 1309]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302]
private theorem hMF_o4 : cFastB 71 70 31 292 70 71 = 1311 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1311 = 36 := by decide +kernel
private theorem hML_o4 : buildCMid 71 70 31 292 (nmin (221 + 1) 70) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1311 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 221 71 70 31 = (244537, 31211426, 11155295) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 163 71 70 31 80 142 0 = 932530 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 163 71 70 31 80 62 932530 = 7463074 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 163 71 70 31 62 0 7463074 = 11616801 := by decide +kernel
private theorem hTR_o4 : triRankFastB 163 221 71 70 31 = 11616801 := by
  apply triRankFastB_of_chunk
  rw [show 221 + 1 = 80 + 142 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 142 = 80 + 62 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 221 71 70 31 292 4 36 cML_o4 rIL_o4 1311 40 323 0 0 = (1186801, 9501651) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 221 71 70 31 292 4 36 cML_o4 rIL_o4 1311 40 283 1186801 9501651 = (7898076, 93312826) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 221 71 70 31 292 4 36 cML_o4 rIL_o4 1311 40 243 7898076 93312826 = (16021616, 346244340) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 221 71 70 31 292 4 36 cML_o4 rIL_o4 1311 40 203 16021616 346244340 = (22197463, 762862022) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 221 71 70 31 292 4 36 cML_o4 rIL_o4 1311 40 163 22197463 762862022 = (26276203, 1198371862) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 221 71 70 31 292 4 36 cML_o4 rIL_o4 1311 40 123 26276203 1198371862 = (28269988, 1487132014) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 221 71 70 31 292 4 36 cML_o4 rIL_o4 1311 40 83 28269988 1487132014 = (28637808, 1553036091) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 221 71 70 31 292 4 36 cML_o4 rIL_o4 1311 40 43 28637808 1553036091 = (28637817, 1553038067) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 221 71 70 31 292 4 36 cML_o4 rIL_o4 1311 40 3 28637817 1553038067 = (28637817, 1553038067) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 221 71 70 31 292 4 36 cML_o4 rIL_o4 1311 3 0 28637817 1553038067 = (28637817, 1553038067) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 221 71 70 31 292 4 = (28637817, 1553038067) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 71 + 292 = 40 + 323 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 323 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win7.lo win7.hi 1 (win7.ones 4) = true := by
  change rowCheck 1801 2050 1 ⟨163, 221, 71, 70, 31, 4, 810⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win7.o5: S=181, D=247, w=84, t=84, u=40, g=5, A=730
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1065, 1104, 1142, 1179, 1215, 1250, 1284, 1317, 1349, 1380, 1410, 1439, 1467, 1494, 1520, 1545, 1569, 1592, 1614, 1635, 1655, 1674, 1692, 1709, 1725, 1740, 1754, 1767, 1779, 1790, 1800, 1809, 1817, 1824, 1830, 1835, 1839, 1842, 1844]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761, 1804]
private theorem hMF_o5 : cFastB 84 84 40 331 84 84 = 1845 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1845 = 42 := by decide +kernel
private theorem hML_o5 : buildCMid 84 84 40 331 (nmin (247 + 1) 84) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1845 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 247 84 84 40 = (380070, 54635370, 20629970) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 181 84 84 40 80 168 0 = 1214151 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 181 84 84 40 80 88 1214151 = 9482761 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 181 84 84 40 80 8 9482761 = 19633771 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 181 84 84 40 8 0 19633771 = 19654861 := by decide +kernel
private theorem hTR_o5 : triRankFastB 181 247 84 84 40 = 19654861 := by
  apply triRankFastB_of_chunk
  rw [show 247 + 1 = 80 + 168 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 168 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 247 84 84 40 331 5 42 cML_o5 rIL_o5 1845 40 375 0 0 = (1335551, 12023177) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 247 84 84 40 331 5 42 cML_o5 rIL_o5 1845 40 335 1335551 12023177 = (9296791, 115513327) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 247 84 84 40 331 5 42 cML_o5 rIL_o5 1845 40 295 9296791 115513327 = (22642890, 439138719) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 247 84 84 40 331 5 42 cML_o5 rIL_o5 1845 40 255 22642890 439138719 = (33688311, 1050813560) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 247 84 84 40 331 5 42 cML_o5 rIL_o5 1845 40 215 33688311 1050813560 = (41818131, 1817858380) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 247 84 84 40 331 5 42 cML_o5 rIL_o5 1845 40 175 41818131 1817858380 = (46995951, 2509096800) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 247 84 84 40 331 5 42 cML_o5 rIL_o5 1845 40 135 46995951 2509096800 = (49305716, 2904475967) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 247 84 84 40 331 5 42 cML_o5 rIL_o5 1845 40 95 49305716 2904475967 = (49658356, 2977012738) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 247 84 84 40 331 5 42 cML_o5 rIL_o5 1845 40 55 49658356 2977012738 = (49658356, 2977012738) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 247 84 84 40 331 5 42 cML_o5 rIL_o5 1845 40 15 49658356 2977012738 = (49658356, 2977012738) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 247 84 84 40 331 5 42 cML_o5 rIL_o5 1845 15 0 49658356 2977012738 = (49658356, 2977012738) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 247 84 84 40 331 5 = (49658356, 2977012738) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 84 + 331 = 40 + 375 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 375 = 40 + 335 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 335 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win7.lo win7.hi 1 (win7.ones 5) = true := by
  change rowCheck 1801 2050 1 ⟨181, 247, 84, 84, 40, 5, 730⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win7.o6: S=197, D=267, w=90, t=88, u=43, g=6, A=652
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1209, 1251, 1292, 1332, 1371, 1409, 1446, 1482, 1517, 1551, 1584, 1616, 1647, 1677, 1706, 1734, 1761, 1787, 1812, 1836, 1859, 1881, 1902, 1922, 1941, 1959, 1976, 1992, 2007, 2021, 2034, 2046, 2057, 2067, 2076, 2084, 2091, 2097, 2102, 2106]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099]
private theorem hMF_o6 : cFastB 90 88 43 357 88 90 = 2109 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2109 = 45 := by decide +kernel
private theorem hML_o6 : buildCMid 90 88 43 357 (nmin (267 + 1) 88) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2109 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 267 90 88 43 = (470440, 73003815, 27361585) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 197 90 88 43 80 188 0 = 1331029 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 197 90 88 43 80 108 1331029 = 10298398 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 197 90 88 43 80 28 10298398 = 26047978 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 197 90 88 43 28 0 26047978 = 26765583 := by decide +kernel
private theorem hTR_o6 : triRankFastB 197 267 90 88 43 = 26765583 := by
  apply triRankFastB_of_chunk
  rw [show 267 + 1 = 80 + 188 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 188 = 80 + 108 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 108 = 80 + 28 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 267 90 88 43 357 6 45 cML_o6 rIL_o6 2109 40 407 0 0 = (1448601, 14486169) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 267 90 88 43 357 6 45 cML_o6 rIL_o6 2109 40 367 1448601 14486169 = (10153691, 136206109) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 267 90 88 43 357 6 45 cML_o6 rIL_o6 2109 40 327 10153691 136206109 = (26605899, 516607352) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 267 90 88 43 357 6 45 cML_o6 rIL_o6 2109 40 287 26605899 516607352 = (40999990, 1260827669) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 267 90 88 43 357 6 45 cML_o6 rIL_o6 2109 40 247 40999990 1260827669 = (52108327, 2261994296) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 267 90 88 43 357 6 45 cML_o6 rIL_o6 2109 40 207 52108327 2261994296 = (59842267, 3264147796) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 267 90 88 43 357 6 45 cML_o6 rIL_o6 2109 40 167 59842267 3264147796 = (64208951, 3998697568) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 267 90 88 43 357 6 45 cML_o6 rIL_o6 2109 40 127 64208951 3998697568 = (65628031, 4289724443) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 267 90 88 43 357 6 45 cML_o6 rIL_o6 2109 40 87 65628031 4289724443 = (65697881, 4306472746) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 267 90 88 43 357 6 45 cML_o6 rIL_o6 2109 40 47 65697881 4306472746 = (65697881, 4306472746) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 267 90 88 43 357 6 45 cML_o6 rIL_o6 2109 40 7 65697881 4306472746 = (65697881, 4306472746) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 267 90 88 43 357 6 45 cML_o6 rIL_o6 2109 7 0 65697881 4306472746 = (65697881, 4306472746) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 267 90 88 43 357 6 = (65697881, 4306472746) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 90 + 357 = 40 + 407 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 407 = 40 + 367 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 367 = 40 + 327 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 327 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win7.lo win7.hi 1 (win7.ones 6) = true := by
  change rowCheck 1801 2050 1 ⟨197, 267, 90, 88, 43, 6, 652⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win7.o7: S=210, D=282, w=94, t=93, u=41, g=7, A=721
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1197, 1239, 1281, 1323, 1365, 1407, 1448, 1488, 1527, 1565, 1602, 1638, 1673, 1707, 1740, 1772, 1803, 1833, 1862, 1890, 1917, 1943, 1968, 1992, 2015, 2037, 2058, 2078, 2097, 2115, 2132, 2148, 2163, 2177, 2190, 2202, 2213, 2223, 2232, 2240, 2247, 2253, 2258, 2262, 2265]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220]
private theorem hMF_o7 : cFastB 94 93 41 376 93 94 = 2267 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2267 = 47 := by decide +kernel
private theorem hML_o7 : buildCMid 94 93 41 376 (nmin (282 + 1) 93) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2267 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 282 94 93 41 = (535059, 87570693, 32314856) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 210 94 93 41 80 203 0 = 1431343 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 210 94 93 41 80 123 1431343 = 10847153 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 210 94 93 41 80 43 10847153 = 30385769 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 210 94 93 41 43 0 30385769 = 32918516 := by decide +kernel
private theorem hTR_o7 : triRankFastB 210 282 94 93 41 = 32918516 := by
  apply triRankFastB_of_chunk
  rw [show 282 + 1 = 80 + 203 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 203 = 80 + 123 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 123 = 80 + 43 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 282 94 93 41 376 7 47 cML_o7 rIL_o7 2267 40 430 0 0 = (1531901, 16848816) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 282 94 93 41 376 7 47 cML_o7 rIL_o7 2267 40 390 1531901 16848816 = (10785091, 155388246) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 282 94 93 41 376 7 47 cML_o7 rIL_o7 2267 40 350 10785091 155388246 = (29257996, 585175235) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 282 94 93 41 376 7 47 cML_o7 rIL_o7 2267 40 310 29257996 585175235 = (46038248, 1431307513) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 282 94 93 41 376 7 47 cML_o7 rIL_o7 2267 40 270 46038248 1431307513 = (59330446, 2605907137) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 282 94 93 41 376 7 47 cML_o7 rIL_o7 2267 40 230 59330446 2605907137 = (68995626, 3842692417) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 282 94 93 41 376 7 47 cML_o7 rIL_o7 2267 40 190 68995626 3842692417 = (75033645, 4851517068) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 282 94 93 41 376 7 47 cML_o7 rIL_o7 2267 40 150 75033645 4851517068 = (77618424, 5381077402) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 282 94 93 41 376 7 47 cML_o7 rIL_o7 2267 40 110 77618424 5381077402 = (77987802, 5469773871) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 282 94 93 41 376 7 47 cML_o7 rIL_o7 2267 40 70 77987802 5469773871 = (77987802, 5469773871) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 282 94 93 41 376 7 47 cML_o7 rIL_o7 2267 40 30 77987802 5469773871 = (77987802, 5469773871) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 282 94 93 41 376 7 47 cML_o7 rIL_o7 2267 30 0 77987802 5469773871 = (77987802, 5469773871) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 282 94 93 41 376 7 = (77987802, 5469773871) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 94 + 376 = 40 + 430 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 430 = 40 + 390 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 390 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win7.lo win7.hi 1 (win7.ones 7) = true := by
  change rowCheck 1801 2050 1 ⟨210, 282, 94, 93, 41, 7, 721⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win7.o8: S=164, D=223, w=71, t=71, u=33, g=8, A=38220
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 798, 830, 861, 891, 920, 948, 975, 1001, 1026, 1050, 1073, 1095, 1116, 1136, 1155, 1173, 1190, 1206, 1221, 1235, 1248, 1260, 1271, 1281, 1290, 1298, 1305, 1311, 1316, 1320, 1323, 1325]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298]
private theorem hMF_o8 : cFastB 71 71 33 294 71 71 = 1326 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1326 = 36 := by decide +kernel
private theorem hML_o8 : buildCMid 71 71 33 294 (nmin (223 + 1) 71) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1326 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 223 71 71 33 = (249951, 32158373, 11468132) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 164 71 71 33 80 144 0 = 909132 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 164 71 71 33 80 64 909132 = 7422746 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 164 71 71 33 64 0 7422746 = 11915331 := by decide +kernel
private theorem hTR_o8 : triRankFastB 164 223 71 71 33 = 11915331 := by
  apply triRankFastB_of_chunk
  rw [show 223 + 1 = 80 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 144 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 223 71 71 33 294 8 36 cML_o8 rIL_o8 1326 40 325 0 0 = (1174901, 14106377) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 223 71 71 33 294 8 36 cML_o8 rIL_o8 1326 40 285 1174901 14106377 = (7837962, 124526154) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 223 71 71 33 294 8 36 cML_o8 rIL_o8 1326 40 245 7837962 124526154 = (15797300, 425725286) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 223 71 71 33 294 8 36 cML_o8 rIL_o8 1326 40 205 15797300 425725286 = (21708980, 874022426) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 223 71 71 33 294 8 36 cML_o8 rIL_o8 1326 40 165 21708980 874022426 = (25499060, 1310468366) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 223 71 71 33 294 8 36 cML_o8 rIL_o8 1326 40 125 25499060 1310468366 = (27188894, 1569034034) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 223 71 71 33 294 8 36 cML_o8 rIL_o8 1326 40 85 27188894 1569034034 = (27404250, 1609243764) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 223 71 71 33 294 8 36 cML_o8 rIL_o8 1326 40 45 27404250 1609243764 = (27404250, 1609243764) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 223 71 71 33 294 8 36 cML_o8 rIL_o8 1326 40 5 27404250 1609243764 = (27404250, 1609243764) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 223 71 71 33 294 8 36 cML_o8 rIL_o8 1326 5 0 27404250 1609243764 = (27404250, 1609243764) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 223 71 71 33 294 8 = (27404250, 1609243764) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 71 + 294 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 325 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win7.lo win7.hi 1 (win7.ones 8) = true := by
  change rowCheck 1801 2050 1 ⟨164, 223, 71, 71, 33, 8, 38220⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win7.o9: S=128, D=174, w=56, t=56, u=26, g=1, A=794
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809]
private theorem hMF_o9 : cFastB 56 56 26 230 56 56 = 837 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_o9 : buildCMid 56 56 26 230 (nmin (174 + 1) 56) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 837 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 174 56 56 26 = (123039, 12368070, 4445289) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 128 56 56 26 80 95 0 = 757182 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 128 56 56 26 80 15 757182 = 4498394 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 128 56 56 26 15 0 4498394 = 4578294 := by decide +kernel
private theorem hTR_o9 : triRankFastB 128 174 56 56 26 = 4578294 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 174 56 56 26 230 1 28 cML_o9 rIL_o9 837 40 246 0 0 = (925001, 4639332) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 174 56 56 26 230 1 28 cML_o9 rIL_o9 837 40 206 925001 4639332 = (5023545, 51776265) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 174 56 56 26 230 1 28 cML_o9 rIL_o9 837 40 166 5023545 51776265 = (8648144, 187680851) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 174 56 56 26 230 1 28 cML_o9 rIL_o9 837 40 126 8648144 187680851 = (10950884, 362637971) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 174 56 56 26 230 1 28 cML_o9 rIL_o9 837 40 86 10950884 362637971 = (11930089, 473518022) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 174 56 56 26 230 1 28 cML_o9 rIL_o9 837 40 46 11930089 473518022 = (12022937, 486979304) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 174 56 56 26 230 1 28 cML_o9 rIL_o9 837 40 6 12022937 486979304 = (12022937, 486979304) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 174 56 56 26 230 1 28 cML_o9 rIL_o9 837 6 0 12022937 486979304 = (12022937, 486979304) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 174 56 56 26 230 1 = (12022937, 486979304) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 56 + 230 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win7.lo win7.hi 1 (win7.ones 9) = true := by
  change rowCheck 1801 2050 1 ⟨128, 174, 56, 56, 26, 1, 794⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win7.h0: S=53, D=72, w=22, t=22, u=10, g=1, A=79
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
private theorem row_h0_ok : rowCheck win7.lo win7.hi 2 (win7.h0) = true := by
  change rowCheck 1801 2050 2 ⟨53, 72, 22, 22, 10, 1, 79⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win7.h1: S=112, D=152, w=49, t=49, u=23, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 395, 417, 438, 458, 477, 495, 512, 528, 543, 557, 570, 582, 593, 603, 612, 620, 627, 633, 638, 642, 645, 647]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632]
private theorem hMF_h1 : cFastB 49 49 23 201 49 49 = 648 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 648 = 25 := by decide +kernel
private theorem hML_h1 : buildCMid 49 49 23 201 (nmin (152 + 1) 49) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 648 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 152 49 49 23 = (83268, 7313220, 2631736) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 112 49 49 23 80 73 0 = 680274 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 112 49 49 23 73 0 680274 = 2719221 := by decide +kernel
private theorem hTR_h1 : triRankFastB 112 152 49 49 23 = 2719221 := by
  apply triRankFastB_of_chunk
  rw [show 152 + 1 = 80 + 73 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 152 49 49 23 201 15 25 cML_h1 rIL_h1 648 40 210 0 0 = (710801, 13525342) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 152 49 49 23 201 15 25 cML_h1 rIL_h1 648 40 170 710801 13525342 = (3102840, 89892885) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 152 49 49 23 201 15 25 cML_h1 rIL_h1 648 40 130 3102840 89892885 = (4593560, 192873765) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 152 49 49 23 201 15 25 cML_h1 rIL_h1 648 40 90 4593560 192873765 = (5064844, 242538851) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 152 49 49 23 201 15 25 cML_h1 rIL_h1 648 40 50 5064844 242538851 = (5069204, 243145722) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 152 49 49 23 201 15 25 cML_h1 rIL_h1 648 40 10 5069204 243145722 = (5069204, 243145722) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 152 49 49 23 201 15 25 cML_h1 rIL_h1 648 10 0 5069204 243145722 = (5069204, 243145722) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 152 49 49 23 201 15 = (5069204, 243145722) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 49 + 201 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win7.lo win7.hi 2 (win7.h1) = true := by
  change rowCheck 1801 2050 2 ⟨112, 152, 49, 49, 23, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win7_ok : windowCheck win7 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
