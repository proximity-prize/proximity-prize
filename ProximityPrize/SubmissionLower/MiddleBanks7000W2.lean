import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026]
private theorem hMF_o4 : cFastB 63 63 29 260 63 63 = 1050 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_o4 : buildCMid 63 63 29 260 (nmin (197 + 1) 63) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1050 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 197 63 63 29 = (174825, 19880875, 7107770) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 145 63 63 29 80 118 0 = 830691 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 145 63 63 29 80 38 830691 = 6232575 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 145 63 63 29 38 0 6232575 = 7376750 := by decide +kernel
private theorem hTR_o4 : triRankFastB 145 197 63 63 29 = 7376750 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 197 63 63 29 260 4 32 cML_o4 rIL_o4 1050 40 283 0 0 = (1044001, 8363115) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 197 63 63 29 260 4 32 cML_o4 rIL_o4 1050 40 243 1044001 8363115 = (6368644, 80674545) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 197 63 63 29 260 4 32 cML_o4 rIL_o4 1050 40 203 6368644 80674545 = (11743146, 282872022) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 197 63 63 29 260 4 32 cML_o4 rIL_o4 1050 40 163 11743146 282872022 = (15475426, 566384602) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 197 63 63 29 260 4 32 cML_o4 rIL_o4 1050 40 123 15475426 566384602 = (17527855, 801580138) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 197 63 63 29 260 4 32 cML_o4 rIL_o4 1050 40 83 17527855 801580138 = (18069215, 882737010) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 197 63 63 29 260 4 32 cML_o4 rIL_o4 1050 40 43 18069215 882737010 = (18074055, 883626587) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 197 63 63 29 260 4 32 cML_o4 rIL_o4 1050 40 3 18074055 883626587 = (18074055, 883626587) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 197 63 63 29 260 4 32 cML_o4 rIL_o4 1050 3 0 18074055 883626587 = (18074055, 883626587) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 197 63 63 29 260 4 = (18074055, 883626587) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 63 + 260 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win2.lo win2.hi 1 (win2.ones 4) = true := by
  change rowCheck 1341 1770 1 ⟨145, 197, 63, 63, 29, 4, 134073⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251, 1253]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251]
private theorem hMF_o5 : cFastB 69 69 32 283 69 69 = 1254 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1254 = 35 := by decide +kernel
private theorem hML_o5 : buildCMid 69 69 32 283 (nmin (214 + 1) 69) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1254 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 214 69 69 32 = (226347, 27991370, 10085922) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 158 69 69 32 80 135 0 = 933093 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 158 69 69 32 80 55 933093 = 7317604 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 158 69 69 32 55 0 7317604 = 10429880 := by decide +kernel
private theorem hTR_o5 : triRankFastB 158 214 69 69 32 = 10429880 := by
  apply triRankFastB_of_chunk
  rw [show 214 + 1 = 80 + 135 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 135 = 80 + 55 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 214 69 69 32 283 5 35 cML_o5 rIL_o5 1254 40 312 0 0 = (1139201, 10261340) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 214 69 69 32 283 5 35 cML_o5 rIL_o5 1254 40 272 1139201 10261340 = (7467149, 96949899) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 214 69 69 32 283 5 35 cML_o5 rIL_o5 1254 40 232 7467149 96949899 = (14770023, 347274155) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 214 69 69 32 283 5 35 cML_o5 rIL_o5 1254 40 192 14770023 347274155 = (20160038, 733506198) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 214 69 69 32 283 5 35 cML_o5 rIL_o5 1254 40 152 20160038 733506198 = (23543678, 1108527898) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 214 69 69 32 283 5 35 cML_o5 rIL_o5 1254 40 112 23543678 1108527898 = (24961088, 1318632655) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 214 69 69 32 283 5 35 cML_o5 rIL_o5 1254 40 72 24961088 1318632655 = (25107503, 1345165547) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 214 69 69 32 283 5 35 cML_o5 rIL_o5 1254 40 32 25107503 1345165547 = (25107503, 1345165547) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 214 69 69 32 283 5 35 cML_o5 rIL_o5 1254 32 0 25107503 1345165547 = (25107503, 1345165547) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 214 69 69 32 283 5 = (25107503, 1345165547) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 69 + 283 = 40 + 312 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 312 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win2.lo win2.hi 1 (win2.ones 5) = true := by
  change rowCheck 1341 1770 1 ⟨158, 214, 69, 69, 32, 5, 26814⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 730, 762, 793, 823, 852, 880, 907, 933, 958, 982, 1005, 1027, 1048, 1068, 1087, 1105, 1122, 1138, 1153, 1167, 1180, 1192, 1203, 1213, 1222, 1230, 1237, 1243, 1248, 1252, 1255, 1257]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233]
private theorem hMF_o6 : cFastB 69 69 33 285 69 69 = 1258 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1258 = 35 := by decide +kernel
private theorem hML_o6 : buildCMid 69 69 33 285 (nmin (216 + 1) 69) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1258 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 216 69 69 33 = (229585, 28623274, 10249878) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 159 69 69 33 80 137 0 = 901546 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 159 69 69 33 80 57 901546 = 7231591 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 159 69 69 33 57 0 7231591 = 10619659 := by decide +kernel
private theorem hTR_o6 : triRankFastB 159 216 69 69 33 = 10619659 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 216 69 69 33 285 6 35 cML_o6 rIL_o6 1258 40 314 0 0 = (1145151, 11459880) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 216 69 69 33 285 6 35 cML_o6 rIL_o6 1258 40 274 1145151 11459880 = (7517133, 105327538) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 216 69 69 33 285 6 35 cML_o6 rIL_o6 1258 40 234 7517133 105327538 = (14854625, 369684559) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 216 69 69 33 285 6 35 cML_o6 rIL_o6 1258 40 194 14854625 369684559 = (20256624, 768348272) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 216 69 69 33 285 6 35 cML_o6 rIL_o6 1258 40 154 20256624 768348272 = (23645824, 1151323892) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 216 69 69 33 285 6 35 cML_o6 rIL_o6 1258 40 114 23645824 1151323892 = (25060199, 1364089195) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 216 69 69 33 285 6 35 cML_o6 rIL_o6 1258 40 74 25060199 1364089195 = (25202569, 1390207671) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 216 69 69 33 285 6 35 cML_o6 rIL_o6 1258 40 34 25202569 1390207671 = (25202569, 1390207671) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 216 69 69 33 285 6 35 cML_o6 rIL_o6 1258 34 0 25202569 1390207671 = (25202569, 1390207671) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 216 69 69 33 285 6 = (25202569, 1390207671) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 69 + 285 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win2.lo win2.hi 1 (win2.ones 6) = true := by
  change rowCheck 1341 1770 1 ⟨159, 216, 69, 69, 33, 6, 25479⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 752, 784, 816, 848, 880, 911, 941, 970, 998, 1025, 1051, 1076, 1100, 1123, 1145, 1166, 1186, 1205, 1223, 1240, 1256, 1271, 1285, 1298, 1310, 1321, 1331, 1340, 1348, 1355, 1361, 1366, 1370, 1373]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360]
private theorem hMF_o7 : cFastB 73 72 31 303 72 73 = 1375 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1375 = 37 := by decide +kernel
private theorem hML_o7 : buildCMid 73 72 31 303 (nmin (230 + 1) 72) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1375 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 230 73 72 31 = (267474, 35473423, 12514930) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 169 73 72 31 80 151 0 = 901651 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 169 73 72 31 80 71 901651 = 7473839 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 169 73 72 31 71 0 7473839 = 13133718 := by decide +kernel
private theorem hTR_o7 : triRankFastB 169 230 73 72 31 = 13133718 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 80 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 151 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 230 73 72 31 303 7 37 cML_o7 rIL_o7 1375 40 336 0 0 = (1222501, 13453788) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 230 73 72 31 303 7 37 cML_o7 rIL_o7 1375 40 296 1222501 13453788 = (8238122, 121683663) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 230 73 72 31 303 7 37 cML_o7 rIL_o7 1375 40 256 8238122 121683663 = (16989963, 427488489) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 230 73 72 31 303 7 37 cML_o7 rIL_o7 1375 40 216 16989963 427488489 = (23660523, 908504236) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 230 73 72 31 303 7 37 cML_o7 rIL_o7 1375 40 176 23660523 908504236 = (28131183, 1407203656) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 230 73 72 31 303 7 37 cML_o7 rIL_o7 1375 40 136 28131183 1407203656 = (30406733, 1748435438) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 230 73 72 31 303 7 37 cML_o7 rIL_o7 1375 40 96 30406733 1748435438 = (30882353, 1836488451) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 230 73 72 31 303 7 37 cML_o7 rIL_o7 1375 40 56 30882353 1836488451 = (30882879, 1836605711) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 230 73 72 31 303 7 37 cML_o7 rIL_o7 1375 40 16 30882879 1836605711 = (30882879, 1836605711) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 230 73 72 31 303 7 37 cML_o7 rIL_o7 1375 16 0 30882879 1836605711 = (30882879, 1836605711) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 230 73 72 31 303 7 = (30882879, 1836605711) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 73 + 303 = 40 + 336 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 336 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win2.lo win2.hi 1 (win2.ones 7) = true := by
  change rowCheck 1341 1770 1 ⟨169, 230, 73, 72, 31, 7, 68487⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1092, 1131, 1170, 1209, 1248, 1286, 1323, 1359, 1394, 1428, 1461, 1493, 1524, 1554, 1583, 1611, 1638, 1664, 1689, 1713, 1736, 1758, 1779, 1799, 1818, 1836, 1853, 1869, 1884, 1898, 1911, 1923, 1934, 1944, 1953, 1961, 1968, 1974, 1979, 1983, 1986]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951]
private theorem hMF_o8 : cFastB 88 87 38 359 87 88 = 1988 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1988 = 44 := by decide +kernel
private theorem hML_o8 : buildCMid 88 87 38 359 (nmin (271 + 1) 87) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 10 1988 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 271 88 87 38 = (453308, 71050517, 25618274) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 200 88 87 38 80 192 0 = 1167580 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 200 88 87 38 80 112 1167580 = 9458447 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 200 88 87 38 80 32 9458447 = 25308178 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 200 88 87 38 32 0 25308178 = 26365850 := by decide +kernel
private theorem hTR_o8 : triRankFastB 200 271 88 87 38 = 26365850 := by
  apply triRankFastB_of_chunk
  rw [show 271 + 1 = 80 + 192 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 192 = 80 + 112 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 112 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 271 88 87 38 359 10 44 cML_o8 rIL_o8 1988 40 407 0 0 = (1448601, 20280573) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 271 88 87 38 359 10 44 cML_o8 rIL_o8 1988 40 367 1448601 20280573 = (10152993, 176820303) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 271 88 87 38 359 10 44 cML_o8 rIL_o8 1988 40 327 10152993 176820303 = (25705929, 633631971) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 271 88 87 38 359 10 44 cML_o8 rIL_o8 1988 40 287 25705929 633631971 = (38848110, 1449017244) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 271 88 87 38 359 10 44 cML_o8 rIL_o8 1988 40 247 38848110 1449017244 = (48832270, 2461663564) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 271 88 87 38 359 10 44 cML_o8 rIL_o8 1988 40 207 48832270 2461663564 = (55635630, 3420517884) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 271 88 87 38 359 10 44 cML_o8 rIL_o8 1988 40 167 55635630 3420517884 = (59266125, 4072699694) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 271 88 87 38 359 10 44 cML_o8 rIL_o8 1988 40 127 59266125 4072699694 = (60226985, 4280639604) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 271 88 87 38 359 10 44 cML_o8 rIL_o8 1988 40 87 60226985 4280639604 = (60242607, 4284585624) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 271 88 87 38 359 10 44 cML_o8 rIL_o8 1988 40 47 60242607 4284585624 = (60242607, 4284585624) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 271 88 87 38 359 10 44 cML_o8 rIL_o8 1988 40 7 60242607 4284585624 = (60242607, 4284585624) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 271 88 87 38 359 10 44 cML_o8 rIL_o8 1988 7 0 60242607 4284585624 = (60242607, 4284585624) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 271 88 87 38 359 10 = (60242607, 4284585624) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 88 + 359 = 40 + 407 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 407 = 40 + 367 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 367 = 40 + 327 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 327 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win2.lo win2.hi 1 (win2.ones 8) = true := by
  change rowCheck 1341 1770 1 ⟨200, 271, 88, 87, 38, 10, 2108⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012, 1014]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989]
private theorem hMF_o9 : cFastB 62 62 28 255 62 62 = 1015 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1015 = 31 := by decide +kernel
private theorem hML_o9 : buildCMid 62 62 28 255 (nmin (193 + 1) 62) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1015 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 193 62 62 28 = (165445, 18442550, 6608665) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 142 62 62 28 80 114 0 = 822226 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 142 62 62 28 80 34 822226 = 5995280 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 142 62 62 28 34 0 5995280 = 6828595 := by decide +kernel
private theorem hTR_o9 : triRankFastB 142 193 62 62 28 = 6828595 := by
  apply triRankFastB_of_chunk
  rw [show 193 + 1 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 193 62 62 28 255 1 31 cML_o9 rIL_o9 1015 40 277 0 0 = (1038051, 5201523) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 193 62 62 28 255 1 31 cML_o9 rIL_o9 1015 40 237 1038051 5201523 = (6252646, 59224329) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 193 62 62 28 255 1 31 cML_o9 rIL_o9 1015 40 197 6252646 59224329 = (11533260, 228768889) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 193 62 62 28 255 1 31 cML_o9 rIL_o9 1015 40 157 11533260 228768889 = (15254960, 487818489) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 193 62 62 28 255 1 31 cML_o9 rIL_o9 1015 40 117 15254960 487818489 = (17352846, 714956455) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 193 62 62 28 255 1 31 cML_o9 rIL_o9 1015 40 77 17352846 714956455 = (17963556, 802792340) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 193 62 62 28 255 1 31 cML_o9 rIL_o9 1015 40 37 17963556 802792340 = (17974155, 804664968) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 193 62 62 28 255 1 31 cML_o9 rIL_o9 1015 37 0 17974155 804664968 = (17974155, 804664968) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 193 62 62 28 255 1 = (17974155, 804664968) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 62 + 255 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win2.lo win2.hi 1 (win2.ones 9) = true := by
  change rowCheck 1341 1770 1 ⟨142, 193, 62, 62, 28, 1, 743⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 146, 158, 169, 179, 188, 196, 203, 209, 214, 218, 221, 223]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222]
private theorem hMF_h0 : cFastB 28 28 13 116 28 28 = 224 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 224 = 14 := by decide +kernel
private theorem hML_h0 : buildCMid 28 28 13 116 (nmin (88 + 1) 28) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 224 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 88 28 28 13 = (16800, 852600, 301875) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 65 28 28 13 80 9 0 = 312363 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 65 28 28 13 9 0 312363 = 322098 := by decide +kernel
private theorem hTR_h0 : triRankFastB 65 88 28 28 13 = 322098 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 88 28 28 13 116 1 14 cML_h0 rIL_h0 224 40 104 0 0 = (340537, 2064858) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 88 28 28 13 116 1 14 cML_h0 rIL_h0 224 40 64 340537 2064858 = (736917, 13057413) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 88 28 28 13 116 1 14 cML_h0 rIL_h0 224 40 24 736917 13057413 = (808478, 17322208) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 88 28 28 13 116 1 14 cML_h0 rIL_h0 224 24 0 808478 17322208 = (808478, 17322208) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 88 28 28 13 116 1 = (808478, 17322208) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 28 + 116 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win2.lo win2.hi 2 (win2.h0) = true := by
  change rowCheck 1341 1770 2 ⟨65, 88, 28, 28, 13, 1, 87⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012, 1014]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836, 874, 912, 951, 990]
private theorem hMF_h1 : cFastB 62 62 28 253 62 62 = 1015 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 1015 = 31 := by decide +kernel
private theorem hML_h1 : buildCMid 62 62 28 253 (nmin (191 + 1) 62) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 19 1015 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 191 62 62 28 = (163415, 18051775, 6525435) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 141 62 62 28 80 112 0 = 853909 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 141 62 62 28 80 32 853909 = 6012299 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 141 62 62 28 32 0 6012299 = 6715810 := by decide +kernel
private theorem hTR_h1 : triRankFastB 141 191 62 62 28 = 6715810 := by
  apply triRankFastB_of_chunk
  rw [show 191 + 1 = 80 + 112 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 112 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 191 62 62 28 253 19 31 cML_h1 rIL_h1 1015 40 275 0 0 = (919051, 21152661) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 191 62 62 28 253 19 31 cML_h1 rIL_h1 1015 40 235 919051 21152661 = (5385508, 157021940) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 191 62 62 28 253 19 31 cML_h1 rIL_h1 1015 40 195 5385508 157021940 = (9350203, 404320577) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 191 62 62 28 253 19 31 cML_h1 rIL_h1 1015 40 155 9350203 404320577 = (11690903, 642370777) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 191 62 62 28 253 19 31 cML_h1 rIL_h1 1015 40 115 11690903 642370777 = (12445809, 747080786) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 191 62 62 28 253 19 31 cML_h1 rIL_h1 1015 40 75 12445809 747080786 = (12458618, 749305270) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 191 62 62 28 253 19 31 cML_h1 rIL_h1 1015 40 35 12458618 749305270 = (12458618, 749305270) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 191 62 62 28 253 19 31 cML_h1 rIL_h1 1015 35 0 12458618 749305270 = (12458618, 749305270) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 191 62 62 28 253 19 = (12458618, 749305270) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 62 + 253 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win2.lo win2.hi 2 (win2.h1) = true := by
  change rowCheck 1341 1770 2 ⟨141, 191, 62, 62, 28, 19, 179⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win2_ok : windowCheck win2 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
