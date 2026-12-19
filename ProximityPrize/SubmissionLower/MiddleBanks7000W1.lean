import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038]
private theorem hMF_o4 : cFastB 63 63 29 262 63 63 = 1050 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_o4 : buildCMid 63 63 29 262 (nmin (199 + 1) 63) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 3 1050 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 199 63 63 29 = (176925, 20297725, 7195380) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 146 63 63 29 80 120 0 = 799413 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 146 63 63 29 80 40 799413 = 6184594 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 146 63 63 29 40 0 6184594 = 7497069 := by decide +kernel
private theorem hTR_o4 : triRankFastB 146 199 63 63 29 = 7497069 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 199 63 63 29 262 3 32 cML_o4 rIL_o4 1050 40 285 0 0 = (1061851, 7443581) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 199 63 63 29 262 3 32 cML_o4 rIL_o4 1050 40 245 1061851 7443581 = (6494131, 75066053) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 199 63 63 29 262 3 32 cML_o4 rIL_o4 1050 40 205 6494131 75066053 = (12041441, 272308915) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 199 63 63 29 262 3 32 cML_o4 rIL_o4 1050 40 165 12041441 272308915 = (15957081, 560610815) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 199 63 63 29 262 3 32 cML_o4 rIL_o4 1050 40 125 15957081 560610815 = (18192737, 811886075) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 199 63 63 29 262 3 32 cML_o4 rIL_o4 1050 40 85 18192737 811886075 = (18870687, 912379690) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 199 63 63 29 262 3 32 cML_o4 rIL_o4 1050 40 45 18870687 912379690 = (18885926, 915137873) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 199 63 63 29 262 3 32 cML_o4 rIL_o4 1050 40 5 18885926 915137873 = (18885926, 915137873) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 199 63 63 29 262 3 32 cML_o4 rIL_o4 1050 5 0 18885926 915137873 = (18885926, 915137873) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 199 63 63 29 262 3 = (18885926, 915137873) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 63 + 262 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win1.lo win1.hi 1 (win1.ones 4) = true := by
  change rowCheck 901 1460 1 ⟨146, 199, 63, 63, 29, 3, 288931⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 692, 723, 753, 782, 810, 837, 863, 888, 912, 935, 957, 978, 998, 1017, 1035, 1052, 1068, 1083, 1097, 1110, 1122, 1133, 1143, 1152, 1160, 1167, 1173, 1178, 1182, 1185, 1187]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160]
private theorem hMF_o6 : cFastB 67 67 32 276 67 67 = 1188 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1188 = 34 := by decide +kernel
private theorem hML_o6 : buildCMid 67 67 32 276 (nmin (209 + 1) 67) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 4 1188 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 209 67 67 32 = (209682, 25305984, 9087166) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 154 67 67 32 80 130 0 = 890369 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 154 67 67 32 80 50 890369 = 6977657 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 154 67 67 32 50 0 6977657 = 9402641 := by decide +kernel
private theorem hTR_o6 : triRankFastB 154 209 67 67 32 = 9402641 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 209 67 67 32 276 4 34 cML_o6 rIL_o6 1188 40 303 0 0 = (1115401, 8932383) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 209 67 67 32 276 4 34 cML_o6 rIL_o6 1188 40 263 1115401 8932383 = (7177805, 87048736) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 209 67 67 32 276 4 34 cML_o6 rIL_o6 1188 40 223 7177805 87048736 = (13916488, 316108414) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 209 67 67 32 276 4 34 cML_o6 rIL_o6 1188 40 183 13916488 316108414 = (18836043, 667839626) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 209 67 67 32 276 4 34 cML_o6 rIL_o6 1188 40 143 18836043 667839626 = (21854803, 1001611986) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 209 67 67 32 276 4 34 cML_o6 rIL_o6 1188 40 103 21854803 1001611986 = (23030592, 1175120510) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 209 67 67 32 276 4 34 cML_o6 rIL_o6 1188 40 63 23030592 1175120510 = (23121228, 1191444662) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 209 67 67 32 276 4 34 cML_o6 rIL_o6 1188 40 23 23121228 1191444662 = (23121228, 1191444662) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 209 67 67 32 276 4 34 cML_o6 rIL_o6 1188 23 0 23121228 1191444662 = (23121228, 1191444662) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 209 67 67 32 276 4 = (23121228, 1191444662) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 67 + 276 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win1.lo win1.hi 1 (win1.ones 6) = true := by
  change rowCheck 901 1460 1 ⟨154, 209, 67, 67, 32, 4, 6781⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 804, 837, 869, 900, 930, 959, 987, 1014, 1040, 1065, 1089, 1112, 1134, 1155, 1175, 1194, 1212, 1229, 1245, 1260, 1274, 1287, 1299, 1310, 1320, 1329, 1337, 1344, 1350, 1355, 1359, 1362, 1364]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343]
private theorem hMF_o7 : cFastB 72 72 34 295 72 72 = 1365 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1365 = 36 := by decide +kernel
private theorem hML_o7 : buildCMid 72 72 34 295 (nmin (223 + 1) 72) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 6 1365 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 223 72 72 34 = (256620, 33076225, 11946410) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 164 72 72 34 80 144 0 = 951538 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 164 72 72 34 80 64 951538 = 7658635 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 164 72 72 34 64 0 7658635 = 12202680 := by decide +kernel
private theorem hTR_o7 : triRankFastB 164 223 72 72 34 = 12202680 := by
  apply triRankFastB_of_chunk
  rw [show 223 + 1 = 80 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 144 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 223 72 72 34 295 6 36 cML_o7 rIL_o7 1365 40 327 0 0 = (1186801, 11875253) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 223 72 72 34 295 6 36 cML_o7 rIL_o7 1365 40 287 1186801 11875253 = (7983401, 109667899) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 223 72 72 34 295 6 36 cML_o7 rIL_o7 1365 40 247 7983401 109667899 = (16386670, 391820246) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 223 72 72 34 295 6 36 cML_o7 rIL_o7 1365 40 207 16386670 391820246 = (22732007, 839314990) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 223 72 72 34 295 6 36 cML_o7 rIL_o7 1365 40 167 22732007 839314990 = (26893547, 1296480170) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 223 72 72 34 295 6 36 cML_o7 rIL_o7 1365 40 127 26893547 1296480170 = (28885517, 1591062762) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 223 72 72 34 295 6 36 cML_o7 rIL_o7 1365 40 87 28885517 1591062762 = (29224917, 1652870380) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 223 72 72 34 295 6 36 cML_o7 rIL_o7 1365 40 47 29224917 1652870380 = (29224917, 1652870380) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 223 72 72 34 295 6 36 cML_o7 rIL_o7 1365 40 7 29224917 1652870380 = (29224917, 1652870380) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 223 72 72 34 295 6 36 cML_o7 rIL_o7 1365 7 0 29224917 1652870380 = (29224917, 1652870380) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 223 72 72 34 295 6 = (29224917, 1652870380) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 72 + 295 = 40 + 327 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 327 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win1.lo win1.hi 1 (win1.ones 7) = true := by
  change rowCheck 901 1460 1 ⟨164, 223, 72, 72, 34, 6, 17240⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1342, 1385, 1427, 1468, 1508, 1547, 1585, 1622, 1658, 1693, 1727, 1760, 1792, 1823, 1853, 1882, 1910, 1937, 1963, 1988, 2012, 2035, 2057, 2078, 2098, 2117, 2135, 2152, 2168, 2183, 2197, 2210, 2222, 2233, 2243, 2252, 2260, 2267, 2273, 2278, 2282, 2285, 2287]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285]
private theorem hMF_o8 : cFastB 94 94 43 388 94 94 = 2288 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2288 = 47 := by decide +kernel
private theorem hML_o8 : buildCMid 94 94 43 388 (nmin (294 + 1) 94) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 10 2288 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 294 94 94 43 = (567424, 96303636, 34465112) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 216 94 94 43 50 245 0 = 283484 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 216 94 94 43 50 195 283484 = 2303334 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 216 94 94 43 50 145 2303334 = 8036227 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 216 94 94 43 50 95 8036227 = 19080777 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 216 94 94 43 50 45 19080777 = 32535152 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 216 94 94 43 45 0 32535152 = 35502325 := by decide +kernel
private theorem hTR_o8 : triRankFastB 216 294 94 94 43 = 35502325 := by
  apply triRankFastB_of_chunk
  rw [show 294 + 1 = 50 + 245 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 245 = 50 + 195 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 195 = 50 + 145 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 145 = 50 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 95 = 50 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  exact hTR_o8_5
private theorem hPK_o8_0 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 40 442 0 0 = (1585451, 22192770) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 40 402 1585451 22192770 = (11190991, 194765220) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 40 362 11190991 194765220 = (30543743, 710418515) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 40 322 30543743 710418515 = (48082740, 1689437498) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 40 282 48082740 1689437498 = (62043339, 3009326224) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 40 242 62043339 3009326224 = (72343139, 4391752424) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 40 202 72343139 4391752424 = (78982139, 5543852224) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 40 162 78982139 5543852224 = (82047765, 6192870837) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 40 122 82047765 6192870837 = (82596395, 6328720090) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 40 82 82596395 6328720090 = (82596453, 6328736932) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 40 42 82596453 6328736932 = (82596453, 6328736932) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 40 2 82596453 6328736932 = (82596453, 6328736932) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 294 94 94 43 388 10 47 cML_o8 rIL_o8 2288 2 0 82596453 6328736932 = (82596453, 6328736932) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 294 94 94 43 388 10 = (82596453, 6328736932) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 94 + 388 = 40 + 442 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 442 = 40 + 402 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 402 = 40 + 362 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 362 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win1.lo win1.hi 1 (win1.ones 8) = true := by
  change rowCheck 901 1460 1 ⟨216, 294, 94, 94, 43, 10, 1048⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 626, 657, 687, 716, 744, 771, 797, 822, 846, 869, 891, 912, 932, 951, 969, 986, 1002, 1017, 1031, 1044, 1056, 1067, 1077, 1086, 1094, 1101, 1107, 1112, 1116, 1119, 1121]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119]
private theorem hMF_o9 : cFastB 65 65 32 269 65 65 = 1122 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1122 = 33 := by decide +kernel
private theorem hML_o9 : buildCMid 65 65 32 269 (nmin (204 + 1) 65) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1122 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 204 65 65 32 = (193545, 22781836, 8144972) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 150 65 65 32 80 125 0 = 847500 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 150 65 65 32 80 45 847500 = 6613381 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 150 65 65 32 45 0 6613381 = 8439920 := by decide +kernel
private theorem hTR_o9 : triRankFastB 150 204 65 65 32 = 8439920 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 204 65 65 32 269 1 33 cML_o9 rIL_o9 1122 40 294 0 0 = (1103501, 5527002) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 204 65 65 32 269 1 33 cML_o9 rIL_o9 1122 40 254 1103501 5527002 = (6964339, 63477576) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 204 65 65 32 269 1 33 cML_o9 rIL_o9 1122 40 214 6964339 63477576 = (13354064, 251822074) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 204 65 65 32 269 1 33 cML_o9 rIL_o9 1122 40 174 13354064 251822074 = (18059187, 562883949) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 204 65 65 32 269 1 33 cML_o9 rIL_o9 1122 40 134 18059187 562883949 = (20969227, 868874089) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 204 65 65 32 269 1 33 cML_o9 rIL_o9 1122 40 94 20969227 868874089 = (22135157, 1034579651) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 204 65 65 32 269 1 33 cML_o9 rIL_o9 1122 40 54 22135157 1034579651 = (22234935, 1051979670) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 204 65 65 32 269 1 33 cML_o9 rIL_o9 1122 40 14 22234935 1051979670 = (22234935, 1051979670) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 204 65 65 32 269 1 33 cML_o9 rIL_o9 1122 14 0 22234935 1051979670 = (22234935, 1051979670) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 204 65 65 32 269 1 = (22234935, 1051979670) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 65 + 269 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win1.lo win1.hi 1 (win1.ones 9) = true := by
  change rowCheck 901 1460 1 ⟨150, 204, 65, 65, 32, 1, 792⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 242, 258, 273, 287, 300, 312, 323, 333, 342, 350, 357, 363, 368, 372, 375, 377]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377]
private theorem hMF_h0 : cFastB 37 37 17 154 37 37 = 378 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 378 = 19 := by decide +kernel
private theorem hML_h0 : buildCMid 37 37 17 154 (nmin (117 + 1) 37) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 378 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 117 37 37 17 = (37611, 2536128, 895047) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 86 37 37 17 80 38 0 = 504186 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 86 37 37 17 38 0 504186 = 945564 := by decide +kernel
private theorem hTR_h0 : triRankFastB 86 117 37 37 17 = 945564 := by
  apply triRankFastB_of_chunk
  rw [show 117 + 1 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 117 37 37 17 154 1 19 cML_h0 rIL_h0 378 40 151 0 0 = (579804, 2951389) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 117 37 37 17 154 1 19 cML_h0 rIL_h0 378 40 111 579804 2951389 = (1756044, 26970428) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 117 37 37 17 154 1 19 cML_h0 rIL_h0 378 40 71 1756044 26970428 = (2349099, 60573008) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 117 37 37 17 154 1 19 cML_h0 rIL_h0 378 40 31 2349099 60573008 = (2434131, 68075014) := by decide +kernel
private theorem hPK_h0_4 : pluckerChunk 117 37 37 17 154 1 19 cML_h0 rIL_h0 378 31 0 2434131 68075014 = (2434131, 68075014) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 117 37 37 17 154 1 = (2434131, 68075014) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 37 + 154 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_3]
  exact hPK_h0_4
private theorem row_h0_ok : rowCheck win1.lo win1.hi 2 (win1.h0) = true := by
  change rowCheck 901 1460 2 ⟨86, 117, 37, 37, 17, 1, 93⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

private def cML_zI : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_zI : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762, 796, 830, 865, 900, 936, 972, 1009]
private theorem hMF_zI : cFastB 62 62 29 255 62 62 = 1020 := by decide +kernel
private theorem hsB_zI : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem hML_zI : buildCMid 62 62 29 255 (nmin (193 + 1) 62) 0 = cML_zI := by decide +kernel
private theorem hRL_zI : buildRInf 15 1020 200 1 = rIL_zI := by decide +kernel
private theorem hPK_zI_0 : pluckerChunk 193 62 62 29 255 15 31 cML_zI rIL_zI 1020 40 277 0 0 = (954751, 18153791) := by decide +kernel
private theorem hPK_zI_1 : pluckerChunk 193 62 62 29 255 15 31 cML_zI rIL_zI 1020 40 237 954751 18153791 = (5648617, 140620961) := by decide +kernel
private theorem hPK_zI_2 : pluckerChunk 193 62 62 29 255 15 31 cML_zI rIL_zI 1020 40 197 5648617 140620961 = (9928336, 385046583) := by decide +kernel
private theorem hPK_zI_3 : pluckerChunk 193 62 62 29 255 15 31 cML_zI rIL_zI 1020 40 157 9928336 385046583 = (12576456, 640547063) := by decide +kernel
private theorem hPK_zI_4 : pluckerChunk 193 62 62 29 255 15 31 cML_zI rIL_zI 1020 40 117 12576456 640547063 = (13607147, 778782114) := by decide +kernel
private theorem hPK_zI_5 : pluckerChunk 193 62 62 29 255 15 31 cML_zI rIL_zI 1020 40 77 13607147 778782114 = (13662653, 788081869) := by decide +kernel
private theorem hPK_zI_6 : pluckerChunk 193 62 62 29 255 15 31 cML_zI rIL_zI 1020 40 37 13662653 788081869 = (13662653, 788081869) := by decide +kernel
private theorem hPK_zI_7 : pluckerChunk 193 62 62 29 255 15 31 cML_zI rIL_zI 1020 37 0 13662653 788081869 = (13662653, 788081869) := by decide +kernel
private theorem hPK_zI : pluckerUGFast 193 62 62 29 255 15 = (13662653, 788081869) := by
  apply pluckerUGFast_of_chunk hMF_zI hsB_zI hML_zI hRL_zI
  rw [show 62 + 255 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_0]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_1]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_2]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_3]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_4]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_5]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_6]
  exact hPK_zI_7
private def cML_vI : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_vI : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem hMF_vI : cFastB 62 62 29 255 62 62 = 1020 := by decide +kernel
private theorem hsB_vI : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem hML_vI : buildCMid 62 62 29 255 (nmin (193 + 1) 62) 0 = cML_vI := by decide +kernel
private theorem hRL_vI : buildRInf 44 1020 200 1 = rIL_vI := by decide +kernel
private theorem hTS_vI : triStatsFast 193 62 62 29 = (166260, 18533825, 6657555) := by decide +kernel
private theorem hTR_vI_0 : triRankChunk 142 62 62 29 80 114 0 = 826443 := by decide +kernel
private theorem hTR_vI_1 : triRankChunk 142 62 62 29 80 34 826443 = 6026905 := by decide +kernel
private theorem hTR_vI_2 : triRankChunk 142 62 62 29 34 0 6026905 = 6861875 := by decide +kernel
private theorem hTR_vI : triRankFastB 142 193 62 62 29 = 6861875 := by
  apply triRankFastB_of_chunk
  rw [show 193 + 1 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_vI_0]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_vI_1]
  exact hTR_vI_2
private theorem hPK_vI_0 : pluckerChunk 193 62 62 29 255 44 31 cML_vI rIL_vI 1020 40 277 0 0 = (782201, 37563839) := by decide +kernel
private theorem hPK_vI_1 : pluckerChunk 193 62 62 29 255 44 31 cML_vI rIL_vI 1020 40 237 782201 37563839 = (4472478, 243384452) := by decide +kernel
private theorem hPK_vI_2 : pluckerChunk 193 62 62 29 255 44 31 cML_vI rIL_vI 1020 40 197 4472478 243384452 = (7474518, 508338972) := by decide +kernel
private theorem hPK_vI_3 : pluckerChunk 193 62 62 29 255 44 31 cML_vI rIL_vI 1020 40 157 7474518 508338972 = (8845473, 682278610) := by decide +kernel
private theorem hPK_vI_4 : pluckerChunk 193 62 62 29 255 44 31 cML_vI rIL_vI 1020 40 117 8845473 682278610 = (8977059, 703450333) := by decide +kernel
private theorem hPK_vI_5 : pluckerChunk 193 62 62 29 255 44 31 cML_vI rIL_vI 1020 40 77 8977059 703450333 = (8977059, 703450333) := by decide +kernel
private theorem hPK_vI_6 : pluckerChunk 193 62 62 29 255 44 31 cML_vI rIL_vI 1020 40 37 8977059 703450333 = (8977059, 703450333) := by decide +kernel
private theorem hPK_vI_7 : pluckerChunk 193 62 62 29 255 44 31 cML_vI rIL_vI 1020 37 0 8977059 703450333 = (8977059, 703450333) := by decide +kernel
private theorem hPK_vI : pluckerUGFast 193 62 62 29 255 44 = (8977059, 703450333) := by
  apply pluckerUGFast_of_chunk hMF_vI hsB_vI hML_vI hRL_vI
  rw [show 62 + 255 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_0]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_1]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_2]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_3]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_4]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_5]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_6]
  exact hPK_vI_7

theorem win1_skewI :
    skewCheck win1.lo win1.hi 25000 win1.mI win1.skI = true := by
  change skewCheck 901 1460 25000 15 ⟨142, 193, 62, 62, 29, 44, 134⟩ = true
  exact skewCheck_of_vals hTS_vI hTR_vI hPK_zI hPK_vI (by decide +kernel)

private def cML_zT : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 349, 372, 394, 415, 435, 454, 472, 489, 505, 520, 534, 547, 559, 570, 580, 589, 597, 604, 610, 615, 619, 622, 624]
private def rIL_zT : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621]
private theorem hMF_zT : cFastB 48 48 24 200 48 48 = 625 := by decide +kernel
private theorem hsB_zT : Nat.sqrt 625 = 25 := by decide +kernel
private theorem hML_zT : buildCMid 48 48 24 200 (nmin (152 + 1) 48) 0 = cML_zT := by decide +kernel
private theorem hRL_zT : buildRInf 24 625 200 1 = rIL_zT := by decide +kernel
private theorem hPK_zT_0 : pluckerChunk 152 48 48 24 200 24 25 cML_zT rIL_zT 625 40 208 0 0 = (657251, 18424600) := by decide +kernel
private theorem hPK_zT_1 : pluckerChunk 152 48 48 24 200 24 25 cML_zT rIL_zT 625 40 168 657251 18424600 = (2744144, 105996075) := by decide +kernel
private theorem hPK_zT_2 : pluckerChunk 152 48 48 24 200 24 25 cML_zT rIL_zT 625 40 128 2744144 105996075 = (3925644, 199953475) := by decide +kernel
private theorem hPK_zT_3 : pluckerChunk 152 48 48 24 200 24 25 cML_zT rIL_zT 625 40 88 3925644 199953475 = (4172409, 228019924) := by decide +kernel
private theorem hPK_zT_4 : pluckerChunk 152 48 48 24 200 24 25 cML_zT rIL_zT 625 40 48 4172409 228019924 = (4172409, 228019924) := by decide +kernel
private theorem hPK_zT_5 : pluckerChunk 152 48 48 24 200 24 25 cML_zT rIL_zT 625 40 8 4172409 228019924 = (4172409, 228019924) := by decide +kernel
private theorem hPK_zT_6 : pluckerChunk 152 48 48 24 200 24 25 cML_zT rIL_zT 625 8 0 4172409 228019924 = (4172409, 228019924) := by decide +kernel
private theorem hPK_zT : pluckerUGFast 152 48 48 24 200 24 = (4172409, 228019924) := by
  apply pluckerUGFast_of_chunk hMF_zT hsB_zT hML_zT hRL_zT
  rw [show 48 + 200 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_0]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_1]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_2]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_3]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_4]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_5]
  exact hPK_zT_6
private def cML_vT : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 349, 372, 394, 415, 435, 454, 472, 489, 505, 520, 534, 547, 559, 570, 580, 589, 597, 604, 610, 615, 619, 622, 624]
private def rIL_vT : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597]
private theorem hMF_vT : cFastB 48 48 24 200 48 48 = 625 := by decide +kernel
private theorem hsB_vT : Nat.sqrt 625 = 25 := by decide +kernel
private theorem hML_vT : buildCMid 48 48 24 200 (nmin (152 + 1) 48) 0 = cML_vT := by decide +kernel
private theorem hRL_vT : buildRInf 13 625 200 1 = rIL_vT := by decide +kernel
private theorem hTS_vT : triStatsFast 152 48 48 24 = (80625, 7062500, 2502100) := by decide +kernel
private theorem hTR_vT_0 : triRankChunk 112 48 48 24 80 73 0 = 649736 := by decide +kernel
private theorem hTR_vT_1 : triRankChunk 112 48 48 24 73 0 649736 = 2642395 := by decide +kernel
private theorem hTR_vT : triRankFastB 112 152 48 48 24 = 2642395 := by
  apply triRankFastB_of_chunk
  rw [show 152 + 1 = 80 + 73 by decide, triRankChunk_add, Nat.zero_add, hTR_vT_0]
  exact hTR_vT_1
private theorem hPK_vT_0 : pluckerChunk 152 48 48 24 200 13 25 cML_vT rIL_vT 625 40 208 0 0 = (722701, 12305718) := by decide +kernel
private theorem hPK_vT_1 : pluckerChunk 152 48 48 24 200 13 25 cML_vT rIL_vT 625 40 168 722701 12305718 = (3097371, 84031445) := by decide +kernel
private theorem hPK_vT_2 : pluckerChunk 152 48 48 24 200 13 25 cML_vT rIL_vT 625 40 128 3097371 84031445 = (4587111, 184599325) := by decide +kernel
private theorem hPK_vT_3 : pluckerChunk 152 48 48 24 200 13 25 cML_vT rIL_vT 625 40 88 4587111 184599325 = (5088880, 236812713) := by decide +kernel
private theorem hPK_vT_4 : pluckerChunk 152 48 48 24 200 13 25 cML_vT rIL_vT 625 40 48 5088880 236812713 = (5096908, 237911725) := by decide +kernel
private theorem hPK_vT_5 : pluckerChunk 152 48 48 24 200 13 25 cML_vT rIL_vT 625 40 8 5096908 237911725 = (5096908, 237911725) := by decide +kernel
private theorem hPK_vT_6 : pluckerChunk 152 48 48 24 200 13 25 cML_vT rIL_vT 625 8 0 5096908 237911725 = (5096908, 237911725) := by decide +kernel
private theorem hPK_vT : pluckerUGFast 152 48 48 24 200 13 = (5096908, 237911725) := by
  apply pluckerUGFast_of_chunk hMF_vT hsB_vT hML_vT hRL_vT
  rw [show 48 + 200 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_0]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_1]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_2]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_3]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_4]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_5]
  exact hPK_vT_6

theorem win1_skewT :
    skewCheck win1.lo win1.hi 25000 win1.mT win1.skT = true := by
  change skewCheck 901 1460 25000 24 ⟨112, 152, 48, 48, 24, 13, 153⟩ = true
  exact skewCheck_of_vals hTS_vT hTR_vT hPK_zT hPK_vT (by decide +kernel)

private def cML_zU : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 482, 503, 523, 542, 560, 577, 593, 608, 622, 635, 647, 658, 668, 677, 685, 692, 698, 703, 707, 710, 712]
private def rIL_zU : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685]
private theorem hMF_zU : cFastB 52 52 22 217 52 52 = 713 := by decide +kernel
private theorem hsB_zU : Nat.sqrt 713 = 26 := by decide +kernel
private theorem hML_zU : buildCMid 52 52 22 217 (nmin (165 + 1) 52) 0 = cML_zU := by decide +kernel
private theorem hRL_zU : buildRInf 22 713 200 1 = rIL_zU := by decide +kernel
private theorem hPK_zU_0 : pluckerChunk 165 52 52 22 217 22 26 cML_zU rIL_zU 713 40 229 0 0 = (746501, 19428183) := by decide +kernel
private theorem hPK_zU_1 : pluckerChunk 165 52 52 22 217 22 26 cML_zU rIL_zU 713 40 189 746501 19428183 = (3476226, 123213913) := by decide +kernel
private theorem hPK_zU_2 : pluckerChunk 165 52 52 22 217 22 26 cML_zU rIL_zU 713 40 149 3476226 123213913 = (5293126, 259004853) := by decide +kernel
private theorem hPK_zU_3 : pluckerChunk 165 52 52 22 217 22 26 cML_zU rIL_zU 713 40 109 5293126 259004853 = (5974446, 335454776) := by decide +kernel
private theorem hPK_zU_4 : pluckerChunk 165 52 52 22 217 22 26 cML_zU rIL_zU 713 40 69 5974446 335454776 = (5993857, 338282488) := by decide +kernel
private theorem hPK_zU_5 : pluckerChunk 165 52 52 22 217 22 26 cML_zU rIL_zU 713 40 29 5993857 338282488 = (5993857, 338282488) := by decide +kernel
private theorem hPK_zU_6 : pluckerChunk 165 52 52 22 217 22 26 cML_zU rIL_zU 713 29 0 5993857 338282488 = (5993857, 338282488) := by decide +kernel
private theorem hPK_zU : pluckerUGFast 165 52 52 22 217 22 = (5993857, 338282488) := by
  apply pluckerUGFast_of_chunk hMF_zU hsB_zU hML_zU hRL_zU
  rw [show 52 + 217 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_0]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_1]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_2]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_3]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_4]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_5]
  exact hPK_zU_6
private def cML_vU : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 482, 503, 523, 542, 560, 577, 593, 608, 622, 635, 647, 658, 668, 677, 685, 692, 698, 703, 707, 710, 712]
private def rIL_vU : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685]
private theorem hMF_vU : cFastB 52 52 22 217 52 52 = 713 := by decide +kernel
private theorem hsB_vU : Nat.sqrt 713 = 26 := by decide +kernel
private theorem hML_vU : buildCMid 52 52 22 217 (nmin (165 + 1) 52) 0 = cML_vU := by decide +kernel
private theorem hRL_vU : buildRInf 22 713 200 1 = rIL_vU := by decide +kernel
private theorem hTS_vU : triStatsFast 165 52 52 22 = (99820, 9488604, 3321568) := by decide +kernel
private theorem hTR_vU_0 : triRankChunk 121 52 52 22 80 86 0 = 663781 := by decide +kernel
private theorem hTR_vU_1 : triRankChunk 121 52 52 22 80 6 663781 = 3505107 := by decide +kernel
private theorem hTR_vU_2 : triRankChunk 121 52 52 22 6 0 3505107 = 3511673 := by decide +kernel
private theorem hTR_vU : triRankFastB 121 165 52 52 22 = 3511673 := by
  apply triRankFastB_of_chunk
  rw [show 165 + 1 = 80 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_vU_0]
  rw [show 86 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_vU_1]
  exact hTR_vU_2
private theorem hPK_vU_0 : pluckerChunk 165 52 52 22 217 22 26 cML_vU rIL_vU 713 40 229 0 0 = (746501, 19428183) := by decide +kernel
private theorem hPK_vU_1 : pluckerChunk 165 52 52 22 217 22 26 cML_vU rIL_vU 713 40 189 746501 19428183 = (3476226, 123213913) := by decide +kernel
private theorem hPK_vU_2 : pluckerChunk 165 52 52 22 217 22 26 cML_vU rIL_vU 713 40 149 3476226 123213913 = (5293126, 259004853) := by decide +kernel
private theorem hPK_vU_3 : pluckerChunk 165 52 52 22 217 22 26 cML_vU rIL_vU 713 40 109 5293126 259004853 = (5974446, 335454776) := by decide +kernel
private theorem hPK_vU_4 : pluckerChunk 165 52 52 22 217 22 26 cML_vU rIL_vU 713 40 69 5974446 335454776 = (5993857, 338282488) := by decide +kernel
private theorem hPK_vU_5 : pluckerChunk 165 52 52 22 217 22 26 cML_vU rIL_vU 713 40 29 5993857 338282488 = (5993857, 338282488) := by decide +kernel
private theorem hPK_vU_6 : pluckerChunk 165 52 52 22 217 22 26 cML_vU rIL_vU 713 29 0 5993857 338282488 = (5993857, 338282488) := by decide +kernel
private theorem hPK_vU : pluckerUGFast 165 52 52 22 217 22 = (5993857, 338282488) := by
  apply pluckerUGFast_of_chunk hMF_vU hsB_vU hML_vU hRL_vU
  rw [show 52 + 217 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_0]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_1]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_2]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_3]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_4]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_5]
  exact hPK_vU_6

theorem win1_skewU :
    skewCheck win1.lo win1.hi 25000 win1.mU win1.skU = true := by
  change skewCheck 901 1460 25000 22 ⟨121, 165, 52, 52, 22, 22, 160⟩ = true
  exact skewCheck_of_vals hTS_vU hTR_vU hPK_zU hPK_vU (by decide +kernel)

theorem win1_ok : windowCheck win1 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

end Koala7000.MiddleBanks
