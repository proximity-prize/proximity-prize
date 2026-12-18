import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win13.o0: S=106, D=144, w=45, t=45, u=20, g=0, A=62566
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
private theorem row_o0_ok : rowCheck win13.lo win13.hi 1 (win13.ones 0) = true := by
  change rowCheck 3251 3430 1 ⟨106, 144, 45, 45, 20, 0, 62566⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win13.o1: S=120, D=163, w=52, t=52, u=23, g=1, A=30507
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 467, 489, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714, 717, 719]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o1 : cFastB 52 52 23 215 52 52 = 720 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 720 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 52 52 23 215 (nmin (163 + 1) 52) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 720 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 163 52 52 23 = (99360, 9345300, 3320160) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 120 52 52 23 80 84 0 = 696366 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 120 52 52 23 80 4 696366 = 3474786 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 120 52 52 23 4 0 3474786 = 3477141 := by decide +kernel
private theorem hTR_o1 : triRankFastB 120 163 52 52 23 = 3477141 := by
  apply triRankFastB_of_chunk
  rw [show 163 + 1 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 163 52 52 23 215 1 26 cML_o1 rIL_o1 720 40 227 0 0 = (859551, 4313853) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 163 52 52 23 215 1 26 cML_o1 rIL_o1 720 40 187 859551 4313853 = (4254563, 47300293) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 163 52 52 23 215 1 26 cML_o1 rIL_o1 720 40 147 4254563 47300293 = (6985455, 161102373) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 163 52 52 23 215 1 26 cML_o1 rIL_o1 720 40 107 6985455 161102373 = (8569455, 288246973) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 163 52 52 23 215 1 26 cML_o1 rIL_o1 720 40 67 8569455 288246973 = (9057961, 344852081) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 163 52 52 23 215 1 26 cML_o1 rIL_o1 720 40 27 9057961 344852081 = (9066740, 346147799) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 163 52 52 23 215 1 26 cML_o1 rIL_o1 720 27 0 9066740 346147799 = (9066740, 346147799) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 163 52 52 23 215 1 = (9066740, 346147799) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 52 + 215 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win13.lo win13.hi 1 (win13.ones 1) = true := by
  change rowCheck 3251 3430 1 ⟨120, 163, 52, 52, 23, 1, 30507⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win13.o2: S=135, D=184, w=58, t=58, u=26, g=2, A=15927
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861]
private theorem hMF_o2 : cFastB 58 58 26 242 58 58 = 891 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem hML_o2 : buildCMid 58 58 26 242 (nmin (184 + 1) 58) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 891 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 184 58 58 26 = (138996, 14735655, 5191938) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 135 58 58 26 80 105 0 = 737274 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 135 58 58 26 80 25 737274 = 5111454 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 135 58 58 26 25 0 5111454 = 5453679 := by decide +kernel
private theorem hTR_o2 : triRankFastB 135 184 58 58 26 = 5453679 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 184 58 58 26 242 2 29 cML_o2 rIL_o2 891 40 260 0 0 = (978551, 5884184) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 184 58 58 26 242 2 29 cML_o2 rIL_o2 891 40 220 978551 5884184 = (5508374, 61724429) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 184 58 58 26 242 2 29 cML_o2 rIL_o2 891 40 180 5508374 61724429 = (9670635, 220303182) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 184 58 58 26 242 2 29 cML_o2 rIL_o2 891 40 140 9670635 220303182 = (12428015, 431705802) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 184 58 58 26 242 2 29 cML_o2 rIL_o2 891 40 100 12428015 431705802 = (13763976, 584857595) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 184 58 58 26 242 2 29 cML_o2 rIL_o2 891 40 60 13763976 584857595 = (13978125, 616482091) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 184 58 58 26 242 2 29 cML_o2 rIL_o2 891 40 20 13978125 616482091 = (13978125, 616482091) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 184 58 58 26 242 2 29 cML_o2 rIL_o2 891 20 0 13978125 616482091 = (13978125, 616482091) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 184 58 58 26 242 2 = (13978125, 616482091) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 58 + 242 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win13.lo win13.hi 1 (win13.ones 2) = true := by
  change rowCheck 3251 3430 1 ⟨135, 184, 58, 58, 26, 2, 15927⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win13.o3: S=151, D=205, w=66, t=66, u=30, g=3, A=5501
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 712, 741, 769, 796, 822, 847, 871, 894, 916, 937, 957, 976, 994, 1011, 1027, 1042, 1056, 1069, 1081, 1092, 1102, 1111, 1119, 1126, 1132, 1137, 1141, 1144, 1146]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138]
private theorem hMF_o3 : cFastB 66 66 30 271 66 66 = 1147 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1147 = 33 := by decide +kernel
private theorem hML_o3 : buildCMid 66 66 30 271 (nmin (205 + 1) 66) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1147 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 205 66 66 30 = (198431, 23502030, 8444090) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 151 66 66 30 80 126 0 = 879031 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 151 66 66 30 80 46 879031 = 6779901 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 151 66 66 30 46 0 6779901 = 8715577 := by decide +kernel
private theorem hTR_o3 : triRankFastB 151 205 66 66 30 = 8715577 := by
  apply triRankFastB_of_chunk
  rw [show 205 + 1 = 80 + 126 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 126 = 80 + 46 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 205 66 66 30 271 3 33 cML_o3 rIL_o3 1147 40 297 0 0 = (1097551, 7692515) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 205 66 66 30 271 3 33 cML_o3 rIL_o3 1147 40 257 1097551 7692515 = (6965901, 78016204) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 205 66 66 30 271 3 33 cML_o3 rIL_o3 1147 40 217 6965901 78016204 = (13357226, 288835473) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 205 66 66 30 271 3 33 cML_o3 rIL_o3 1147 40 177 13357226 288835473 = (17997511, 615167525) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 205 66 66 30 271 3 33 cML_o3 rIL_o3 1147 40 137 17997511 615167525 = (20802611, 921824645) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 205 66 66 30 271 3 33 cML_o3 rIL_o3 1147 40 97 20802611 921824645 = (21843927, 1073937096) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 205 66 66 30 271 3 33 cML_o3 rIL_o3 1147 40 57 21843927 1073937096 = (21909441, 1085629759) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 205 66 66 30 271 3 33 cML_o3 rIL_o3 1147 40 17 21909441 1085629759 = (21909441, 1085629759) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 205 66 66 30 271 3 33 cML_o3 rIL_o3 1147 17 0 21909441 1085629759 = (21909441, 1085629759) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 205 66 66 30 271 3 = (21909441, 1085629759) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 66 + 271 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win13.lo win13.hi 1 (win13.ones 3) = true := by
  change rowCheck 3251 3430 1 ⟨151, 205, 66, 66, 30, 3, 5501⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win13.o4: S=161, D=219, w=69, t=69, u=31, g=4, A=46566
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 752, 783, 813, 842, 870, 897, 923, 948, 972, 995, 1017, 1038, 1058, 1077, 1095, 1112, 1128, 1143, 1157, 1170, 1182, 1193, 1203, 1212, 1220, 1227, 1233, 1238, 1242, 1245, 1247]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230]
private theorem hMF_o4 : cFastB 69 69 31 288 69 69 = 1248 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1248 = 35 := by decide +kernel
private theorem hML_o4 : buildCMid 69 69 31 288 (nmin (219 + 1) 69) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1248 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 219 69 69 31 = (231504, 29210896, 10298640) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 161 69 69 31 80 140 0 = 860191 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 161 69 69 31 80 60 860191 = 7066220 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 161 69 69 31 60 0 7066220 = 10850683 := by decide +kernel
private theorem hTR_o4 : triRankFastB 161 219 69 69 31 = 10850683 := by
  apply triRankFastB_of_chunk
  rw [show 219 + 1 = 80 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 140 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 219 69 69 31 288 4 35 cML_o4 rIL_o4 1248 40 317 0 0 = (1174901, 9406773) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 219 69 69 31 288 4 35 cML_o4 rIL_o4 1248 40 277 1174901 9406773 = (7712091, 92225522) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 219 69 69 31 288 4 35 cML_o4 rIL_o4 1248 40 237 7712091 92225522 = (15318857, 339840401) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 219 69 69 31 288 4 35 cML_o4 rIL_o4 1248 40 197 15318857 339840401 = (21041535, 737743435) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 219 69 69 31 288 4 35 cML_o4 rIL_o4 1248 40 157 21041535 737743435 = (24767535, 1143179635) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 219 69 69 31 288 4 35 cML_o4 rIL_o4 1248 40 117 24767535 1143179635 = (26513834, 1399304605) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 219 69 69 31 288 4 35 cML_o4 rIL_o4 1248 40 77 26513834 1399304605 = (26786864, 1448550633) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 219 69 69 31 288 4 35 cML_o4 rIL_o4 1248 40 37 26786864 1448550633 = (26786864, 1448550633) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 219 69 69 31 288 4 35 cML_o4 rIL_o4 1248 37 0 26786864 1448550633 = (26786864, 1448550633) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 219 69 69 31 288 4 = (26786864, 1448550633) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 69 + 288 = 40 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 317 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win13.lo win13.hi 1 (win13.ones 4) = true := by
  change rowCheck 3251 3430 1 ⟨161, 219, 69, 69, 31, 4, 46566⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win13.o5: S=173, D=236, w=75, t=75, u=34, g=5, A=29204
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 909, 942, 974, 1005, 1035, 1064, 1092, 1119, 1145, 1170, 1194, 1217, 1239, 1260, 1280, 1299, 1317, 1334, 1350, 1365, 1379, 1392, 1404, 1415, 1425, 1434, 1442, 1449, 1455, 1460, 1464, 1467, 1469]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437]
private theorem hMF_o5 : cFastB 75 75 34 311 75 75 = 1470 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1470 = 38 := by decide +kernel
private theorem hML_o5 : buildCMid 75 75 34 311 (nmin (236 + 1) 75) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1470 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 236 75 75 34 = (293265, 39921035, 14192605) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 173 75 75 34 80 157 0 = 924899 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 173 75 75 34 80 77 924899 = 7750620 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 173 75 75 34 77 0 7750620 = 14683630 := by decide +kernel
private theorem hTR_o5 : triRankFastB 173 236 75 75 34 = 14683630 := by
  apply triRankFastB_of_chunk
  rw [show 236 + 1 = 80 + 157 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 157 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 236 75 75 34 311 5 38 cML_o5 rIL_o5 1470 40 346 0 0 = (1270101, 11435898) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 236 75 75 34 311 5 38 cML_o5 rIL_o5 1470 40 306 1270101 11435898 = (8713906, 109358910) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 236 75 75 34 311 5 38 cML_o5 rIL_o5 1470 40 266 8713906 109358910 = (18673717, 405978556) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 236 75 75 34 311 5 38 cML_o5 rIL_o5 1470 40 226 18673717 405978556 = (26504087, 916487746) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 236 75 75 34 311 5 38 cML_o5 rIL_o5 1470 40 186 26504087 916487746 = (31984927, 1490022566) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 236 75 75 34 311 5 38 cML_o5 rIL_o5 1470 40 146 31984927 1490022566 = (35114172, 1938787795) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 236 75 75 34 311 5 38 cML_o5 rIL_o5 1470 40 106 35114172 1938787795 = (36101912, 2116407920) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 236 75 75 34 311 5 38 cML_o5 rIL_o5 1470 40 66 36101912 2116407920 = (36136625, 2123817684) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 236 75 75 34 311 5 38 cML_o5 rIL_o5 1470 40 26 36136625 2123817684 = (36136625, 2123817684) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 236 75 75 34 311 5 38 cML_o5 rIL_o5 1470 26 0 36136625 2123817684 = (36136625, 2123817684) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 236 75 75 34 311 5 = (36136625, 2123817684) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 75 + 311 = 40 + 346 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 346 = 40 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 306 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win13.lo win13.hi 1 (win13.ones 5) = true := by
  change rowCheck 3251 3430 1 ⟨173, 236, 75, 75, 34, 5, 29204⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win13.o6: S=185, D=251, w=80, t=80, u=37, g=6, A=61090
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1006, 1042, 1077, 1111, 1144, 1176, 1207, 1237, 1266, 1294, 1321, 1347, 1372, 1396, 1419, 1441, 1462, 1482, 1501, 1519, 1536, 1552, 1567, 1581, 1594, 1606, 1617, 1627, 1636, 1644, 1651, 1657, 1662, 1666, 1669, 1671]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659]
private theorem hMF_o6 : cFastB 80 80 37 331 80 80 = 1672 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1672 = 40 := by decide +kernel
private theorem hML_o6 : buildCMid 80 80 37 331 (nmin (251 + 1) 80) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1672 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 251 80 80 37 = (354464, 51339178, 18328008) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 185 80 80 37 80 172 0 = 1025168 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 185 80 80 37 80 92 1025168 = 8477343 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 185 80 80 37 80 12 8477343 = 19038148 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 185 80 80 37 12 0 19038148 = 19102485 := by decide +kernel
private theorem hTR_o6 : triRankFastB 185 251 80 80 37 = 19102485 := by
  apply triRankFastB_of_chunk
  rw [show 251 + 1 = 80 + 172 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 172 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 251 80 80 37 331 6 40 cML_o6 rIL_o6 1672 40 371 0 0 = (1353401, 13536745) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 251 80 80 37 331 6 40 cML_o6 rIL_o6 1672 40 331 1353401 13536745 = (9429323, 126607925) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 251 80 80 37 331 6 40 cML_o6 rIL_o6 1672 40 291 9429323 126607925 = (21726798, 470386487) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 251 80 80 37 331 6 40 cML_o6 rIL_o6 1672 40 251 21726798 470386487 = (31697302, 1087967666) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 251 80 80 37 331 6 40 cML_o6 rIL_o6 1672 40 211 31697302 1087967666 = (39002542, 1828486106) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 251 80 80 37 331 6 40 cML_o6 rIL_o6 1672 40 171 39002542 1828486106 = (43632582, 2479273346) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 251 80 80 37 331 6 40 cML_o6 rIL_o6 1672 40 131 43632582 2479273346 = (45653806, 2839496911) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 251 80 80 37 331 6 40 cML_o6 rIL_o6 1672 40 91 45653806 2839496911 = (45926992, 2897511183) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 251 80 80 37 331 6 40 cML_o6 rIL_o6 1672 40 51 45926992 2897511183 = (45926992, 2897511183) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 251 80 80 37 331 6 40 cML_o6 rIL_o6 1672 40 11 45926992 2897511183 = (45926992, 2897511183) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 251 80 80 37 331 6 40 cML_o6 rIL_o6 1672 11 0 45926992 2897511183 = (45926992, 2897511183) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 251 80 80 37 331 6 = (45926992, 2897511183) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 80 + 331 = 40 + 371 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 371 = 40 + 331 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 331 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win13.lo win13.hi 1 (win13.ones 6) = true := by
  change rowCheck 3251 3430 1 ⟨185, 251, 80, 80, 37, 6, 61090⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win13.o7: S=197, D=268, w=86, t=86, u=39, g=7, A=34780
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1100, 1140, 1179, 1217, 1254, 1290, 1325, 1359, 1392, 1424, 1455, 1485, 1514, 1542, 1569, 1595, 1620, 1644, 1667, 1689, 1710, 1730, 1749, 1767, 1784, 1800, 1815, 1829, 1842, 1854, 1865, 1875, 1884, 1892, 1899, 1905, 1910, 1914, 1917, 1919]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896]
private theorem hMF_o7 : cFastB 86 86 39 354 86 86 = 1920 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1920 = 43 := by decide +kernel
private theorem hML_o7 : buildCMid 86 86 39 354 (nmin (268 + 1) 86) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1920 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 268 86 86 39 = (433920, 67162400, 24086520) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 197 86 86 39 80 189 0 = 1087316 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 197 86 86 39 80 109 1087316 = 9064835 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 197 86 86 39 80 29 9064835 = 23982355 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 197 86 86 39 29 0 23982355 = 24773475 := by decide +kernel
private theorem hTR_o7 : triRankFastB 197 268 86 86 39 = 24773475 := by
  apply triRankFastB_of_chunk
  rw [show 268 + 1 = 80 + 189 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 189 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 268 86 86 39 354 7 43 cML_o7 rIL_o7 1920 40 400 0 0 = (1448601, 15934770) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 268 86 86 39 354 7 43 cML_o7 rIL_o7 1920 40 360 1448601 15934770 = (10153691, 146359800) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 268 86 86 39 354 7 43 cML_o7 rIL_o7 1920 40 320 10153691 146359800 = (25351130, 544171728) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 268 86 86 39 354 7 43 cML_o7 rIL_o7 1920 40 280 25351130 544171728 = (38201297, 1288058713) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 268 86 86 39 354 7 43 cML_o7 rIL_o7 1920 40 240 38201297 1288058713 = (48013217, 2240327433) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 268 86 86 39 354 7 43 cML_o7 rIL_o7 1920 40 200 48013217 2240327433 = (54753137, 3160397753) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 268 86 86 39 354 7 43 cML_o7 rIL_o7 1920 40 160 54753137 3160397753 = (58428487, 3803972245) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 268 86 86 39 354 7 43 cML_o7 rIL_o7 1920 40 120 58428487 3803972245 = (59481487, 4026869497) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 268 86 86 39 354 7 43 cML_o7 rIL_o7 1920 40 80 59481487 4026869497 = (59508223, 4033468942) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 268 86 86 39 354 7 43 cML_o7 rIL_o7 1920 40 40 59508223 4033468942 = (59508223, 4033468942) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 268 86 86 39 354 7 43 cML_o7 rIL_o7 1920 40 0 59508223 4033468942 = (59508223, 4033468942) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 268 86 86 39 354 7 = (59508223, 4033468942) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 86 + 354 = 40 + 400 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 400 = 40 + 360 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 360 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win13.lo win13.hi 1 (win13.ones 7) = true := by
  change rowCheck 3251 3430 1 ⟨197, 268, 86, 86, 39, 7, 34780⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win13.o8: S=210, D=286, w=92, t=92, u=40, g=8, A=60452
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1148, 1189, 1230, 1271, 1312, 1353, 1393, 1432, 1470, 1507, 1543, 1578, 1612, 1645, 1677, 1708, 1738, 1767, 1795, 1822, 1848, 1873, 1897, 1920, 1942, 1963, 1983, 2002, 2020, 2037, 2053, 2068, 2082, 2095, 2107, 2118, 2128, 2137, 2145, 2152, 2158, 2163, 2167, 2170, 2172]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148]
private theorem hMF_o8 : cFastB 92 92 40 378 92 92 = 2173 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2173 = 46 := by decide +kernel
private theorem hML_o8 : buildCMid 92 92 40 378 (nmin (286 + 1) 92) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2173 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 286 92 92 40 = (523693, 86526687, 30984356) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 210 92 92 40 80 207 0 = 1143183 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 210 92 92 40 80 127 1143183 = 9572148 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 210 92 92 40 80 47 9572148 = 28580112 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 210 92 92 40 47 0 28580112 = 31804270 := by decide +kernel
private theorem hTR_o8 : triRankFastB 210 286 92 92 40 = 31804270 := by
  apply triRankFastB_of_chunk
  rw [show 286 + 1 = 80 + 207 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 207 = 80 + 127 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 127 = 80 + 47 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 286 92 92 40 378 8 46 cML_o8 rIL_o8 2173 40 430 0 0 = (1549751, 18594434) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 286 92 92 40 378 8 46 cML_o8 rIL_o8 2173 40 390 1549751 18594434 = (10920391, 168243304) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 286 92 92 40 378 8 46 cML_o8 rIL_o8 2173 40 350 10920391 168243304 = (29076379, 624767411) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 286 92 92 40 378 8 46 cML_o8 rIL_o8 2173 40 310 29076379 624767411 = (45258699, 1502474832) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 286 92 92 40 378 8 46 cML_o8 rIL_o8 2173 40 270 45258699 1502474832 = (58048718, 2690015393) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 286 92 92 40 378 8 46 cML_o8 rIL_o8 2173 40 230 58048718 2690015393 = (67361938, 3923776633) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 286 92 92 40 378 8 46 cML_o8 rIL_o8 2173 40 190 67361938 3923776633 = (73198359, 4925614867) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 286 92 92 40 378 8 46 cML_o8 rIL_o8 2173 40 150 73198359 4925614867 = (75700099, 5449772539) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 286 92 92 40 378 8 46 cML_o8 rIL_o8 2173 40 110 75700099 5449772539 = (76050778, 5535580812) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 286 92 92 40 378 8 46 cML_o8 rIL_o8 2173 40 70 76050778 5535580812 = (76050778, 5535580812) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 286 92 92 40 378 8 46 cML_o8 rIL_o8 2173 40 30 76050778 5535580812 = (76050778, 5535580812) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 286 92 92 40 378 8 46 cML_o8 rIL_o8 2173 30 0 76050778 5535580812 = (76050778, 5535580812) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 286 92 92 40 378 8 = (76050778, 5535580812) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 92 + 378 = 40 + 430 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 430 = 40 + 390 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 390 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win13.lo win13.hi 1 (win13.ones 8) = true := by
  change rowCheck 3251 3430 1 ⟨210, 286, 92, 92, 40, 8, 60452⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win13.o9: S=157, D=213, w=69, t=69, u=32, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251, 1253]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222]
private theorem hMF_o9 : cFastB 69 69 32 282 69 69 = 1254 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1254 = 35 := by decide +kernel
private theorem hML_o9 : buildCMid 69 69 32 282 (nmin (213 + 1) 69) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1254 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 213 69 69 32 = (225093, 27723014, 10028579) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 157 69 69 32 80 134 0 = 933093 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 157 69 69 32 80 54 933093 = 7305804 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 157 69 69 32 54 0 7305804 = 10275011 := by decide +kernel
private theorem hTR_o9 : triRankFastB 157 213 69 69 32 = 10275011 := by
  apply triRankFastB_of_chunk
  rw [show 213 + 1 = 80 + 134 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 134 = 80 + 54 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 40 311 0 0 = (1157051, 5793303) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 40 271 1157051 5793303 = (7604572, 66964107) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 40 231 7604572 66964107 = (15249720, 270675281) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 40 191 15249720 270675281 = (21086129, 630989564) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 40 151 21086129 630989564 = (24917609, 1017773824) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 40 111 24917609 1017773824 = (26760630, 1273573450) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 40 71 26760630 1273573450 = (27083320, 1329279708) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 40 31 27083320 1329279708 = (27083320, 1329279708) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 213 69 69 32 282 1 35 cML_o9 rIL_o9 1254 31 0 27083320 1329279708 = (27083320, 1329279708) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 213 69 69 32 282 1 = (27083320, 1329279708) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 69 + 282 = 40 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 311 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win13.lo win13.hi 1 (win13.ones 9) = true := by
  change rowCheck 3251 3430 1 ⟨157, 213, 69, 69, 32, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win13.h0: S=35, D=48, w=14, t=14, u=6, g=1, A=71
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_h0 : cFastB 14 14 6 62 14 14 = 63 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 14 14 6 62 (nmin (48 + 1) 14) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 63 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 48 14 14 6 = (2646, 72429, 23436) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 35 14 14 6 49 0 0 = 27566 := by decide +kernel
private theorem hTR_h0 : triRankFastB 35 48 14 14 6 = 27566 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 48 14 14 6 62 1 7 cML_h0 rIL_h0 63 40 36 0 0 = (58538, 596779) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 48 14 14 6 62 1 7 cML_h0 rIL_h0 63 36 0 58538 596779 = (66238, 844996) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 48 14 14 6 62 1 = (66238, 844996) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 14 + 62 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win13.lo win13.hi 2 (win13.h0) = true := by
  change rowCheck 3251 3430 2 ⟨35, 48, 14, 14, 6, 1, 71⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win13.h1: S=100, D=136, w=43, t=43, u=20, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 314, 333, 351, 368, 384, 399, 413, 426, 438, 449, 459, 468, 476, 483, 489, 494, 498, 501, 503]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495]
private theorem hMF_h1 : cFastB 43 43 20 179 43 43 = 504 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 504 = 22 := by decide +kernel
private theorem hML_h1 : buildCMid 43 43 20 179 (nmin (136 + 1) 43) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 504 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 136 43 43 20 = (58212, 4562880, 1613178) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 100 43 43 20 80 57 0 = 582768 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 100 43 43 20 57 0 582768 = 1699968 := by decide +kernel
private theorem hTR_h1 : triRankFastB 100 136 43 43 20 = 1699968 := by
  apply triRankFastB_of_chunk
  rw [show 136 + 1 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 136 43 43 20 179 12 22 cML_h1 rIL_h1 504 40 182 0 0 = (633451, 10157432) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 136 43 43 20 179 12 22 cML_h1 rIL_h1 504 40 142 633451 10157432 = (2276761, 63164230) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 136 43 43 20 179 12 22 cML_h1 rIL_h1 504 40 102 2276761 63164230 = (3131161, 123289390) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 136 43 43 20 179 12 22 cML_h1 rIL_h1 504 40 62 3131161 123289390 = (3270118, 137635750) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 136 43 43 20 179 12 22 cML_h1 rIL_h1 504 40 22 3270118 137635750 = (3270118, 137635750) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 136 43 43 20 179 12 22 cML_h1 rIL_h1 504 22 0 3270118 137635750 = (3270118, 137635750) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 136 43 43 20 179 12 = (3270118, 137635750) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 43 + 179 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win13.lo win13.hi 2 (win13.h1) = true := by
  change rowCheck 3251 3430 2 ⟨100, 136, 43, 43, 20, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win13_ok : windowCheck win13 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
