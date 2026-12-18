import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win19.o0: S=114, D=155, w=49, t=49, u=22, g=0, A=25446
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 413, 434, 454, 473, 491, 508, 524, 539, 553, 566, 578, 589, 599, 608, 616, 623, 629, 634, 638, 641, 643]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600, 625]
private theorem hMF_o0 : cFastB 49 49 22 204 49 49 = 644 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 644 = 25 := by decide +kernel
private theorem hML_o0 : buildCMid 49 49 22 204 (nmin (155 + 1) 49) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 644 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 155 49 49 22 = (84686, 7565390, 2669840) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 114 49 49 22 80 76 0 = 650884 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 114 49 49 22 76 0 650884 = 2817303 := by decide +kernel
private theorem hTR_o0 : triRankFastB 114 155 49 49 22 = 2817303 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 213 0 0 = (817901, 3288829) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 173 817901 3288829 = (3776075, 39281205) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 133 3776075 39281205 = (6036310, 134432268) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 93 6036310 134432268 = (7268854, 233670324) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 53 7268854 233670324 = (7564054, 267537179) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 13 7564054 267537179 = (7564490, 267601918) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 13 0 7564490 267601918 = (7564490, 267601918) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 155 49 49 22 204 0 = (7564490, 267601918) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 49 + 204 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  exact hPK_o0_6
private theorem row_o0_ok : rowCheck win19.lo win19.hi 1 (win19.ones 0) = true := by
  change rowCheck 3301 3375 1 ⟨114, 155, 49, 49, 22, 0, 25446⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win19.o1: S=129, D=175, w=56, t=56, u=26, g=1, A=27444
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809]
private theorem hMF_o1 : cFastB 56 56 26 231 56 56 = 837 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_o1 : buildCMid 56 56 26 231 (nmin (175 + 1) 56) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 837 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 175 56 56 26 = (123876, 12514545, 4476330) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 129 56 56 26 80 96 0 = 757182 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 129 56 56 26 80 16 757182 = 4566747 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 129 56 56 26 16 0 4566747 = 4662831 := by decide +kernel
private theorem hTR_o1 : triRankFastB 129 175 56 56 26 = 4662831 := by
  apply triRankFastB_of_chunk
  rw [show 175 + 1 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 175 56 56 26 231 1 28 cML_o1 rIL_o1 837 40 247 0 0 = (930951, 4668921) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 175 56 56 26 231 1 28 cML_o1 rIL_o1 837 40 207 930951 4668921 = (5059464, 52150551) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 175 56 56 26 231 1 28 cML_o1 rIL_o1 837 40 167 5059464 52150551 = (8717543, 189352098) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 175 56 56 26 231 1 28 cML_o1 rIL_o1 837 40 127 8717543 189352098 = (11053763, 366928038) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 175 56 56 26 231 1 28 cML_o1 rIL_o1 837 40 87 11053763 366928038 = (12064394, 481488953) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 175 56 56 26 231 1 28 cML_o1 rIL_o1 837 40 47 12064394 481488953 = (12167063, 496395771) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 175 56 56 26 231 1 28 cML_o1 rIL_o1 837 40 7 12167063 496395771 = (12167063, 496395771) := by decide +kernel
private theorem hPK_o1_7 : pluckerChunk 175 56 56 26 231 1 28 cML_o1 rIL_o1 837 7 0 12167063 496395771 = (12167063, 496395771) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 175 56 56 26 231 1 = (12167063, 496395771) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 56 + 231 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_6]
  exact hPK_o1_7
private theorem row_o1_ok : rowCheck win19.lo win19.hi 1 (win19.ones 1) = true := by
  change rowCheck 3301 3375 1 ⟨129, 175, 56, 56, 26, 1, 27444⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win19.o2: S=144, D=196, w=63, t=63, u=28, g=2, A=29888
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 666, 693, 719, 744, 768, 791, 813, 834, 854, 873, 891, 908, 924, 939, 953, 966, 978, 989, 999, 1008, 1016, 1023, 1029, 1034, 1038, 1041, 1043]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015]
private theorem hMF_o2 : cFastB 63 63 28 259 63 63 = 1044 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 1044 = 32 := by decide +kernel
private theorem hML_o2 : buildCMid 63 63 28 259 (nmin (196 + 1) 63) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 1044 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 196 63 63 28 = (172782, 19561080, 7003906) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 144 63 63 28 80 117 0 = 825798 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 144 63 63 28 80 37 825798 = 6160630 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 144 63 63 28 37 0 6160630 = 7216615 := by decide +kernel
private theorem hTR_o2 : triRankFastB 144 196 63 63 28 = 7216615 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 196 63 63 28 259 2 32 cML_o2 rIL_o2 1044 40 282 0 0 = (1049951, 6310652) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 196 63 63 28 259 2 32 cML_o2 rIL_o2 1044 40 242 1049951 6310652 = (6399265, 67072498) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 196 63 63 28 259 2 32 cML_o2 rIL_o2 1044 40 202 6399265 67072498 = (11875970, 250683058) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 196 63 63 28 259 2 32 cML_o2 rIL_o2 1044 40 162 11875970 250683058 = (15743370, 526075618) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 196 63 63 28 259 2 32 cML_o2 rIL_o2 1044 40 122 15743370 526075618 = (17940446, 767603086) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 196 63 63 28 259 2 32 cML_o2 rIL_o2 1044 40 82 17940446 767603086 = (18597816, 863373900) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 196 63 63 28 259 2 32 cML_o2 rIL_o2 1044 40 42 18597816 863373900 = (18611522, 865820390) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 196 63 63 28 259 2 32 cML_o2 rIL_o2 1044 40 2 18611522 865820390 = (18611522, 865820390) := by decide +kernel
private theorem hPK_o2_8 : pluckerChunk 196 63 63 28 259 2 32 cML_o2 rIL_o2 1044 2 0 18611522 865820390 = (18611522, 865820390) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 196 63 63 28 259 2 = (18611522, 865820390) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 63 + 259 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_7]
  exact hPK_o2_8
private theorem row_o2_ok : rowCheck win19.lo win19.hi 1 (win19.ones 2) = true := by
  change rowCheck 3301 3375 1 ⟨144, 196, 63, 63, 28, 2, 29888⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win19.o3: S=158, D=215, w=69, t=69, u=31, g=3, A=37762
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 752, 783, 813, 842, 870, 897, 923, 948, 972, 995, 1017, 1038, 1058, 1077, 1095, 1112, 1128, 1143, 1157, 1170, 1182, 1193, 1203, 1212, 1220, 1227, 1233, 1238, 1242, 1245, 1247]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242]
private theorem hMF_o3 : cFastB 69 69 31 284 69 69 = 1248 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1248 = 35 := by decide +kernel
private theorem hML_o3 : buildCMid 69 69 31 284 (nmin (215 + 1) 69) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1248 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 215 69 69 31 = (226512, 28125136, 10070864) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 158 69 69 31 80 136 0 = 893851 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 158 69 69 31 80 56 893851 = 7164686 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 158 69 69 31 56 0 7164686 = 10380691 := by decide +kernel
private theorem hTR_o3 : triRankFastB 158 215 69 69 31 = 10380691 := by
  apply triRankFastB_of_chunk
  rw [show 215 + 1 = 80 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 136 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 215 69 69 31 284 3 35 cML_o3 rIL_o3 1248 40 313 0 0 = (1157051, 8107405) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 215 69 69 31 284 3 35 cML_o3 rIL_o3 1248 40 273 1157051 8107405 = (7585607, 82786737) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 215 69 69 31 284 3 35 cML_o3 rIL_o3 1248 40 233 7585607 82786737 = (15089504, 312708411) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 215 69 69 31 284 3 35 cML_o3 rIL_o3 1248 40 193 15089504 312708411 = (20732515, 691192240) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 215 69 69 31 284 3 35 cML_o3 rIL_o3 1248 40 153 20732515 691192240 = (24379075, 1078818360) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 215 69 69 31 284 3 35 cML_o3 rIL_o3 1248 40 113 24379075 1078818360 = (26052301, 1319777531) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 215 69 69 31 284 3 35 cML_o3 rIL_o3 1248 40 73 26052301 1319777531 = (26297086, 1363219226) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 215 69 69 31 284 3 35 cML_o3 rIL_o3 1248 40 33 26297086 1363219226 = (26297086, 1363219226) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 215 69 69 31 284 3 35 cML_o3 rIL_o3 1248 33 0 26297086 1363219226 = (26297086, 1363219226) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 215 69 69 31 284 3 = (26297086, 1363219226) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 69 + 284 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win19.lo win19.hi 1 (win19.ones 3) = true := by
  change rowCheck 3301 3375 1 ⟨158, 215, 69, 69, 31, 3, 37762⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win19.o4: S=172, D=234, w=75, t=75, u=34, g=4, A=34985
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 909, 942, 974, 1005, 1035, 1064, 1092, 1119, 1145, 1170, 1194, 1217, 1239, 1260, 1280, 1299, 1317, 1334, 1350, 1365, 1379, 1392, 1404, 1415, 1425, 1434, 1442, 1449, 1455, 1460, 1464, 1467, 1469]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452]
private theorem hMF_o4 : cFastB 75 75 34 309 75 75 = 1470 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1470 = 38 := by decide +kernel
private theorem hML_o4 : buildCMid 75 75 34 309 (nmin (234 + 1) 75) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1470 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 234 75 75 34 = (290325, 39228665, 14046655) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 172 75 75 34 80 155 0 = 961062 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 172 75 75 34 80 75 961062 = 7893060 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 172 75 75 34 75 0 7893060 = 14484295 := by decide +kernel
private theorem hTR_o4 : triRankFastB 172 234 75 75 34 = 14484295 := by
  apply triRankFastB_of_chunk
  rw [show 234 + 1 = 80 + 155 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 155 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 234 75 75 34 309 4 38 cML_o4 rIL_o4 1470 40 344 0 0 = (1264151, 10118358) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 234 75 75 34 309 4 38 cML_o4 rIL_o4 1470 40 304 1264151 10118358 = (8669756, 100055827) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 234 75 75 34 309 4 38 cML_o4 rIL_o4 1470 40 264 8669756 100055827 = (18612442, 379488137) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 234 75 75 34 309 4 38 cML_o4 rIL_o4 1470 40 224 18612442 379488137 = (26460995, 872847180) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 234 75 75 34 309 4 38 cML_o4 rIL_o4 1470 40 184 26460995 872847180 = (31961635, 1435322480) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 234 75 75 34 309 4 38 cML_o4 rIL_o4 1470 40 144 31961635 1435322480 = (35110865, 1879345719) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 234 75 75 34 309 4 38 cML_o4 rIL_o4 1470 40 104 35110865 1879345719 = (36119175, 2058209282) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 234 75 75 34 309 4 38 cML_o4 rIL_o4 1470 40 64 36119175 2058209282 = (36157359, 2066261998) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 234 75 75 34 309 4 38 cML_o4 rIL_o4 1470 40 24 36157359 2066261998 = (36157359, 2066261998) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 234 75 75 34 309 4 38 cML_o4 rIL_o4 1470 24 0 36157359 2066261998 = (36157359, 2066261998) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 234 75 75 34 309 4 = (36157359, 2066261998) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 75 + 309 = 40 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 344 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win19.lo win19.hi 1 (win19.ones 4) = true := by
  change rowCheck 3301 3375 1 ⟨172, 234, 75, 75, 34, 4, 34985⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win19.o5: S=185, D=252, w=81, t=81, u=37, g=5, A=43839
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1044, 1080, 1115, 1149, 1182, 1214, 1245, 1275, 1304, 1332, 1359, 1385, 1410, 1434, 1457, 1479, 1500, 1520, 1539, 1557, 1574, 1590, 1605, 1619, 1632, 1644, 1655, 1665, 1674, 1682, 1689, 1695, 1700, 1704, 1707, 1709]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677]
private theorem hMF_o5 : cFastB 81 81 37 333 81 81 = 1710 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1710 = 41 := by decide +kernel
private theorem hML_o5 : buildCMid 81 81 37 333 (nmin (252 + 1) 81) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1710 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 252 81 81 37 = (363375, 52896570, 19003040) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 185 81 81 37 80 173 0 = 1027611 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 185 81 81 37 80 93 1027611 = 8540309 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 185 81 81 37 80 13 8540309 = 19368034 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 185 81 81 37 13 0 19368034 = 19448114 := by decide +kernel
private theorem hTR_o5 : triRankFastB 185 252 81 81 37 = 19448114 := by
  apply triRankFastB_of_chunk
  rw [show 252 + 1 = 80 + 173 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 173 = 80 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 93 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 252 81 81 37 333 5 41 cML_o5 rIL_o5 1710 40 374 0 0 = (1365301, 12290122) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 252 81 81 37 333 5 41 cML_o5 rIL_o5 1710 40 334 1365301 12290122 = (9519510, 118285407) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 252 81 81 37 333 5 41 cML_o5 rIL_o5 1710 40 294 9519510 118285407 = (22268292, 448686848) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 252 81 81 37 333 5 41 cML_o5 rIL_o5 1710 40 254 22268292 448686848 = (32721820, 1062392026) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 252 81 81 37 333 5 41 cML_o5 rIL_o5 1710 40 214 32721820 1062392026 = (40457300, 1820464286) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 252 81 81 37 333 5 41 cML_o5 rIL_o5 1710 40 174 40457300 1820464286 = (45456780, 2506534946) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 252 81 81 37 333 5 41 cML_o5 rIL_o5 1710 40 134 45456780 2506534946 = (47770629, 2911603115) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 252 81 81 37 333 5 41 cML_o5 rIL_o5 1710 40 94 47770629 2911603115 = (48158129, 2992850448) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 252 81 81 37 333 5 41 cML_o5 rIL_o5 1710 40 54 48158129 2992850448 = (48158129, 2992850448) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 252 81 81 37 333 5 41 cML_o5 rIL_o5 1710 40 14 48158129 2992850448 = (48158129, 2992850448) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 252 81 81 37 333 5 41 cML_o5 rIL_o5 1710 14 0 48158129 2992850448 = (48158129, 2992850448) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 252 81 81 37 333 5 = (48158129, 2992850448) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 81 + 333 = 40 + 374 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 374 = 40 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 334 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win19.lo win19.hi 1 (win19.ones 5) = true := by
  change rowCheck 3301 3375 1 ⟨185, 252, 81, 81, 37, 5, 43839⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win19.o6: S=199, D=271, w=87, t=87, u=39, g=6, A=47432
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1100, 1140, 1180, 1219, 1257, 1294, 1330, 1365, 1399, 1432, 1464, 1495, 1525, 1554, 1582, 1609, 1635, 1660, 1684, 1707, 1729, 1750, 1770, 1789, 1807, 1824, 1840, 1855, 1869, 1882, 1894, 1905, 1915, 1924, 1932, 1939, 1945, 1950, 1954, 1957, 1959]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917]
private theorem hMF_o6 : cFastB 87 87 39 358 87 87 = 1960 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1960 = 44 := by decide +kernel
private theorem hML_o6 : buildCMid 87 87 39 358 (nmin (271 + 1) 87) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1960 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 271 87 87 39 = (447860, 70099400, 25126200) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 199 87 87 39 80 192 0 = 1089024 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 199 87 87 39 80 112 1089024 = 9117355 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 199 87 87 39 80 32 9117355 = 24738407 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 199 87 87 39 32 0 24738407 = 25790095 := by decide +kernel
private theorem hTR_o6 : triRankFastB 199 271 87 87 39 = 25790095 := by
  apply triRankFastB_of_chunk
  rw [show 271 + 1 = 80 + 192 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 192 = 80 + 112 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 112 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 271 87 87 39 358 6 44 cML_o6 rIL_o6 1960 40 405 0 0 = (1472401, 14723525) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 271 87 87 39 358 6 44 cML_o6 rIL_o6 1960 40 365 1472401 14723525 = (10334091, 138605265) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 271 87 87 39 358 6 44 cML_o6 rIL_o6 1960 40 325 10334091 138605265 = (26132737, 524739065) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 271 87 87 39 358 6 44 cML_o6 rIL_o6 1960 40 285 26132737 524739065 = (39687182, 1268289035) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 271 87 87 39 358 6 44 cML_o6 rIL_o6 1960 40 245 39687182 1268289035 = (50157822, 2250019155) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 271 87 87 39 358 6 44 cML_o6 rIL_o6 1960 40 205 50157822 2250019155 = (57492462, 3227384475) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 271 87 87 39 358 6 44 cML_o6 rIL_o6 1960 40 165 57492462 3227384475 = (61694056, 3950079738) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 271 87 87 39 358 6 44 cML_o6 rIL_o6 1960 40 125 61694056 3950079738 = (63095356, 4242875563) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 271 87 87 39 358 6 44 cML_o6 rIL_o6 1960 40 85 63095356 4242875563 = (63169749, 4260979704) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 271 87 87 39 358 6 44 cML_o6 rIL_o6 1960 40 45 63169749 4260979704 = (63169749, 4260979704) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 271 87 87 39 358 6 44 cML_o6 rIL_o6 1960 40 5 63169749 4260979704 = (63169749, 4260979704) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 271 87 87 39 358 6 44 cML_o6 rIL_o6 1960 5 0 63169749 4260979704 = (63169749, 4260979704) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 271 87 87 39 358 6 = (63169749, 4260979704) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 87 + 358 = 40 + 405 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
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
private theorem row_o6_ok : rowCheck win19.lo win19.hi 1 (win19.ones 6) = true := by
  change rowCheck 3301 3375 1 ⟨199, 271, 87, 87, 39, 6, 47432⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win19.o7: S=212, D=288, w=93, t=93, u=42, g=7, A=44693
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1247, 1290, 1333, 1375, 1416, 1456, 1495, 1533, 1570, 1606, 1641, 1675, 1708, 1740, 1771, 1801, 1830, 1858, 1885, 1911, 1936, 1960, 1983, 2005, 2026, 2046, 2065, 2083, 2100, 2116, 2131, 2145, 2158, 2170, 2181, 2191, 2200, 2208, 2215, 2221, 2226, 2230, 2233, 2235]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220]
private theorem hMF_o7 : cFastB 93 93 42 381 93 93 = 2236 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2236 = 47 := by decide +kernel
private theorem hML_o7 : buildCMid 93 93 42 381 (nmin (288 + 1) 93) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2236 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 288 93 93 42 = (542230, 90263966, 32540852) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 212 93 93 42 80 209 0 = 1199463 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 212 93 93 42 80 129 1199463 = 9892817 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 212 93 93 42 80 49 9892817 = 29673736 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 212 93 93 42 49 0 29673736 = 33329682 := by decide +kernel
private theorem hTR_o7 : triRankFastB 212 288 93 93 42 = 33329682 := by
  apply triRankFastB_of_chunk
  rw [show 288 + 1 = 80 + 209 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 209 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 288 93 93 42 381 7 47 cML_o7 rIL_o7 2236 40 434 0 0 = (1567601, 17240550) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 288 93 93 42 381 7 47 cML_o7 rIL_o7 2236 40 394 1567601 17240550 = (11055691, 159257580) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 288 93 93 42 381 7 47 cML_o7 rIL_o7 2236 40 354 11055691 159257580 = (29892222, 600774475) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 288 93 93 42 381 7 47 cML_o7 rIL_o7 2236 40 314 29892222 600774475 = (46957896, 1473295705) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 288 93 93 42 381 7 47 cML_o7 rIL_o7 2236 40 274 46957896 1473295705 = (60567935, 2688522258) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 288 93 93 42 381 7 47 cML_o7 rIL_o7 2236 40 234 60567935 2688522258 = (70600495, 3981874138) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 288 93 93 42 381 7 47 cML_o7 rIL_o7 2236 40 194 70600495 3981874138 = (77055455, 5067158818) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 288 93 93 42 381 7 47 cML_o7 rIL_o7 2236 40 154 77055455 5067158818 = (80036485, 5681570581) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 288 93 93 42 381 7 47 cML_o7 rIL_o7 2236 40 114 80036485 5681570581 = (80578525, 5812617992) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 288 93 93 42 381 7 47 cML_o7 rIL_o7 2236 40 74 80578525 5812617992 = (80578621, 5812645237) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 288 93 93 42 381 7 47 cML_o7 rIL_o7 2236 40 34 80578621 5812645237 = (80578621, 5812645237) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 288 93 93 42 381 7 47 cML_o7 rIL_o7 2236 34 0 80578621 5812645237 = (80578621, 5812645237) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 288 93 93 42 381 7 = (80578621, 5812645237) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 93 + 381 = 40 + 434 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 434 = 40 + 394 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 394 = 40 + 354 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 354 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win19.lo win19.hi 1 (win19.ones 7) = true := by
  change rowCheck 3301 3375 1 ⟨212, 288, 93, 93, 42, 7, 44693⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win19.o8: S=225, D=306, w=98, t=98, u=45, g=8, A=53612
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1127, 1173, 1219, 1265, 1311, 1357, 1403, 1449, 1494, 1538, 1581, 1623, 1664, 1704, 1743, 1781, 1818, 1854, 1889, 1923, 1956, 1988, 2019, 2049, 2078, 2106, 2133, 2159, 2184, 2208, 2231, 2253, 2274, 2294, 2313, 2331, 2348, 2364, 2379, 2393, 2406, 2418, 2429, 2439, 2448, 2456, 2463, 2469, 2474, 2478, 2481, 2483]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442]
private theorem hMF_o8 : cFastB 98 98 45 404 98 98 = 2484 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2484 = 49 := by decide +kernel
private theorem hML_o8 : buildCMid 98 98 45 404 (nmin (306 + 1) 98) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2484 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 306 98 98 45 = (640872, 113234175, 40597668) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 225 98 98 45 80 227 0 = 1219845 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 225 98 98 45 80 147 1219845 = 10233767 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 225 98 98 45 80 67 10233767 = 32963885 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 225 98 98 45 67 0 32963885 = 41794878 := by decide +kernel
private theorem hTR_o8 : triRankFastB 225 306 98 98 45 = 41794878 := by
  apply triRankFastB_of_chunk
  rw [show 306 + 1 = 80 + 227 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 227 = 80 + 147 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 147 = 80 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 306 98 98 45 404 8 49 cML_o8 rIL_o8 2484 40 462 0 0 = (1668751, 20019214) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 306 98 98 45 404 8 49 cML_o8 rIL_o8 2484 40 422 1668751 20019214 = (11822391, 182043084) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 306 98 98 45 404 8 49 cML_o8 rIL_o8 2484 40 382 11822391 182043084 = (33522756, 683668540) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 306 98 98 45 404 8 49 cML_o8 rIL_o8 2484 40 342 33522756 683668540 = (54296241, 1691520331) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 306 98 98 45 404 8 49 cML_o8 rIL_o8 2484 40 302 54296241 1691520331 = (71307254, 3152364490) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 306 98 98 45 404 8 49 cML_o8 rIL_o8 2484 40 262 71307254 3152364490 = (84345534, 4789607890) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 306 98 98 45 404 8 49 cML_o8 rIL_o8 2484 40 222 84345534 4789607890 = (93409414, 6285542490) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 306 98 98 45 404 8 49 cML_o8 rIL_o8 2484 40 182 93409414 6285542490 = (98512170, 7325208252) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 306 98 98 45 404 8 49 cML_o8 rIL_o8 2484 40 142 98512170 7325208252 = (100196440, 7731181896) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 306 98 98 45 404 8 49 cML_o8 rIL_o8 2484 40 102 100196440 7731181896 = (100291601, 7757486065) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 306 98 98 45 404 8 49 cML_o8 rIL_o8 2484 40 62 100291601 7757486065 = (100291601, 7757486065) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 306 98 98 45 404 8 49 cML_o8 rIL_o8 2484 40 22 100291601 7757486065 = (100291601, 7757486065) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 306 98 98 45 404 8 49 cML_o8 rIL_o8 2484 22 0 100291601 7757486065 = (100291601, 7757486065) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 306 98 98 45 404 8 = (100291601, 7757486065) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 98 + 404 = 40 + 462 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 462 = 40 + 422 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 422 = 40 + 382 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 382 = 40 + 342 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 342 = 40 + 302 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 302 = 40 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 262 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win19.lo win19.hi 1 (win19.ones 8) = true := by
  change rowCheck 3301 3375 1 ⟨225, 306, 98, 98, 45, 8, 53612⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win19.o9: S=182, D=247, w=81, t=81, u=38, g=1, A=796
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1013, 1050, 1086, 1121, 1155, 1188, 1220, 1251, 1281, 1310, 1338, 1365, 1391, 1416, 1440, 1463, 1485, 1506, 1526, 1545, 1563, 1580, 1596, 1611, 1625, 1638, 1650, 1661, 1671, 1680, 1688, 1695, 1701, 1706, 1710, 1713, 1715]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678]
private theorem hMF_o9 : cFastB 81 81 38 328 81 81 = 1716 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1716 = 41 := by decide +kernel
private theorem hML_o9 : buildCMid 81 81 38 328 (nmin (247 + 1) 81) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1716 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 247 81 81 38 = (356070, 50938030, 18642000) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 182 81 81 38 80 168 0 = 1112053 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 182 81 81 38 80 88 1112053 = 8890855 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 182 81 81 38 80 8 8890855 = 18755235 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 182 81 81 38 8 0 18755235 = 18776445 := by decide +kernel
private theorem hTR_o9 : triRankFastB 182 247 81 81 38 = 18776445 := by
  apply triRankFastB_of_chunk
  rw [show 247 + 1 = 80 + 168 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 168 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  exact hTR_o9_3
private theorem hPK_o9_0 : pluckerChunk 247 81 81 38 328 1 41 cML_o9 rIL_o9 1716 40 369 0 0 = (1359351, 6799329) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 247 81 81 38 328 1 41 cML_o9 rIL_o9 1716 40 329 1359351 6799329 = (9476565, 79823154) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 247 81 81 38 328 1 41 cML_o9 rIL_o9 1716 40 289 9476565 79823154 = (22348334, 336087346) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 247 81 81 38 328 1 41 cML_o9 rIL_o9 1716 40 249 22348334 336087346 = (33165193, 865883241) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 247 81 81 38 328 1 41 cML_o9 rIL_o9 1716 40 209 33165193 865883241 = (41290673, 1577807081) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 247 81 81 38 328 1 41 cML_o9 rIL_o9 1716 40 169 41290673 1577807081 = (46670553, 2260233321) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 247 81 81 38 328 1 41 cML_o9 rIL_o9 1716 40 129 46670553 2260233321 = (49341978, 2700474352) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 247 81 81 38 328 1 41 cML_o9 rIL_o9 1716 40 89 49341978 2700474352 = (49917048, 2815456582) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 247 81 81 38 328 1 41 cML_o9 rIL_o9 1716 40 49 49917048 2815456582 = (49918427, 2815784154) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 247 81 81 38 328 1 41 cML_o9 rIL_o9 1716 40 9 49918427 2815784154 = (49918427, 2815784154) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 247 81 81 38 328 1 41 cML_o9 rIL_o9 1716 9 0 49918427 2815784154 = (49918427, 2815784154) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 247 81 81 38 328 1 = (49918427, 2815784154) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 81 + 328 = 40 + 369 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 369 = 40 + 329 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 329 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  exact hPK_o9_10
private theorem row_o9_ok : rowCheck win19.lo win19.hi 1 (win19.ones 9) = true := by
  change rowCheck 3301 3375 1 ⟨182, 247, 81, 81, 38, 1, 796⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win19.h0: S=36, D=49, w=14, t=14, u=6, g=1, A=72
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
private theorem row_h0_ok : rowCheck win19.lo win19.hi 2 (win19.h0) = true := by
  change rowCheck 3301 3375 2 ⟨36, 49, 14, 14, 6, 1, 72⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win19.h1: S=111, D=151, w=49, t=49, u=23, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 395, 417, 438, 458, 477, 495, 512, 528, 543, 557, 570, 582, 593, 603, 612, 620, 627, 633, 638, 642, 645, 647]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636]
private theorem hMF_h1 : cFastB 49 49 23 200 49 49 = 648 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 648 = 25 := by decide +kernel
private theorem hML_h1 : buildCMid 49 49 23 200 (nmin (151 + 1) 49) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 648 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 151 49 49 23 = (82620, 7214724, 2610708) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 111 49 49 23 80 72 0 = 680274 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 111 49 49 23 72 0 680274 = 2662521 := by decide +kernel
private theorem hTR_h1 : triRankFastB 111 151 49 49 23 = 2662521 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 151 49 49 23 200 12 25 cML_h1 rIL_h1 648 40 209 0 0 = (722701, 11583017) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 151 49 49 23 200 12 25 cML_h1 rIL_h1 648 40 169 722701 11583017 = (3177784, 81424191) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 151 49 49 23 200 12 25 cML_h1 rIL_h1 648 40 129 3177784 81424191 = (4743024, 183493711) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 151 49 49 23 200 12 25 cML_h1 rIL_h1 648 40 89 4743024 183493711 = (5283409, 238553067) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 151 49 49 23 200 12 25 cML_h1 rIL_h1 648 40 49 5283409 238553067 = (5294637, 240062939) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 151 49 49 23 200 12 25 cML_h1 rIL_h1 648 40 9 5294637 240062939 = (5294637, 240062939) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 151 49 49 23 200 12 25 cML_h1 rIL_h1 648 9 0 5294637 240062939 = (5294637, 240062939) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 151 49 49 23 200 12 = (5294637, 240062939) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 49 + 200 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win19.lo win19.hi 2 (win19.h1) = true := by
  change rowCheck 3301 3375 2 ⟨111, 151, 49, 49, 23, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win19_ok : windowCheck win19 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
