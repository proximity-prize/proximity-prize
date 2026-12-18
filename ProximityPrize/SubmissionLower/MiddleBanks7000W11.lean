import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win11.o0: S=114, D=155, w=49, t=49, u=22, g=0, A=18049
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
private theorem row_o0_ok : rowCheck win11.lo win11.hi 1 (win11.ones 0) = true := by
  change rowCheck 2366 2450 1 ⟨114, 155, 49, 49, 22, 0, 18049⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win11.o1: S=125, D=170, w=54, t=54, u=24, g=1, A=34091
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 499, 522, 544, 565, 585, 604, 622, 639, 655, 670, 684, 697, 709, 720, 730, 739, 747, 754, 760, 765, 769, 772, 774]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753]
private theorem hMF_o1 : cFastB 54 54 24 224 54 54 = 775 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 775 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 54 54 24 224 (nmin (170 + 1) 54) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 775 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 170 54 54 24 = (111600, 10941450, 3875700) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 125 54 54 24 80 91 0 = 710740 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 125 54 54 24 80 11 710740 = 4029611 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 125 54 54 24 11 0 4029611 = 4063216 := by decide +kernel
private theorem hTR_o1 : triRankFastB 125 170 54 54 24 = 4063216 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 170 54 54 24 224 1 27 cML_o1 rIL_o1 775 40 238 0 0 = (901201, 4520976) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 170 54 54 24 224 1 27 cML_o1 rIL_o1 775 40 198 901201 4520976 = (4678089, 50106651) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 170 54 54 24 224 1 27 cML_o1 rIL_o1 775 40 158 4678089 50106651 = (7871583, 176680899) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 170 54 54 24 224 1 27 cML_o1 rIL_o1 775 40 118 7871583 176680899 = (9834923, 330353359) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 170 54 54 24 224 1 27 cML_o1 rIL_o1 775 40 78 9834923 330353359 = (10584518, 416545739) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 170 54 54 24 224 1 27 cML_o1 rIL_o1 775 40 38 10584518 416545739 = (10627880, 422890125) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 170 54 54 24 224 1 27 cML_o1 rIL_o1 775 38 0 10627880 422890125 = (10627880, 422890125) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 170 54 54 24 224 1 = (10627880, 422890125) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 54 + 224 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win11.lo win11.hi 1 (win11.ones 1) = true := by
  change rowCheck 2366 2450 1 ⟨125, 170, 54, 54, 24, 1, 34091⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win11.o2: S=136, D=185, w=59, t=59, u=26, g=2, A=24795
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891]
private theorem hMF_o2 : cFastB 59 59 26 244 59 59 = 918 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 918 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 59 59 26 244 (nmin (185 + 1) 59) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 918 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 185 59 59 26 = (143667, 15336261, 5449104) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 136 59 59 26 80 106 0 = 769962 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 136 59 59 26 80 26 769962 = 5297916 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 136 59 59 26 26 0 5297916 = 5682027 := by decide +kernel
private theorem hTR_o2 : triRankFastB 136 185 59 59 26 = 5682027 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 185 59 59 26 244 2 30 cML_o2 rIL_o2 918 40 263 0 0 = (984501, 5919723) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 185 59 59 26 244 2 30 cML_o2 rIL_o2 918 40 223 984501 5919723 = (5624888, 62208610) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 185 59 59 26 244 2 30 cML_o2 rIL_o2 918 40 183 5624888 62208610 = (9966759, 223689454) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 185 59 59 26 244 2 30 cML_o2 rIL_o2 918 40 143 9966759 223689454 = (12866159, 442922154) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 185 59 59 26 244 2 30 cML_o2 rIL_o2 918 40 103 12866159 442922154 = (14300159, 605952649) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 185 59 59 26 244 2 30 cML_o2 rIL_o2 918 40 63 14300159 605952649 = (14551016, 642849343) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 185 59 59 26 244 2 30 cML_o2 rIL_o2 918 40 23 14551016 642849343 = (14551016, 642849343) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 185 59 59 26 244 2 30 cML_o2 rIL_o2 918 23 0 14551016 642849343 = (14551016, 642849343) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 185 59 59 26 244 2 = (14551016, 642849343) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 59 + 244 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win11.lo win11.hi 1 (win11.ones 2) = true := by
  change rowCheck 2366 2450 1 ⟨136, 185, 59, 59, 26, 2, 24795⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win11.o3: S=145, D=197, w=63, t=63, u=29, g=3, A=47710
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038]
private theorem hMF_o3 : cFastB 63 63 29 260 63 63 = 1050 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 63 63 29 260 (nmin (197 + 1) 63) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1050 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 197 63 63 29 = (174825, 19880875, 7107770) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 145 63 63 29 80 118 0 = 830691 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 145 63 63 29 80 38 830691 = 6232575 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 145 63 63 29 38 0 6232575 = 7376750 := by decide +kernel
private theorem hTR_o3 : triRankFastB 145 197 63 63 29 = 7376750 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 197 63 63 29 260 3 32 cML_o3 rIL_o3 1050 40 283 0 0 = (1049951, 7360603) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 197 63 63 29 260 3 32 cML_o3 rIL_o3 1050 40 243 1049951 7360603 = (6413741, 74137075) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 197 63 63 29 260 3 32 cML_o3 rIL_o3 1050 40 203 6413741 74137075 = (11877051, 268320557) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 197 63 63 29 260 3 32 cML_o3 rIL_o3 1050 40 163 11877051 268320557 = (15708691, 550299737) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 197 63 63 29 260 3 32 cML_o3 rIL_o3 1050 40 123 15708691 550299737 = (17860411, 791900917) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 197 63 63 29 260 3 32 cML_o3 rIL_o3 1050 40 83 17860411 791900917 = (18476061, 882939547) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 197 63 63 29 260 3 32 cML_o3 rIL_o3 1050 40 43 18476061 882939547 = (18485854, 884712180) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 197 63 63 29 260 3 32 cML_o3 rIL_o3 1050 40 3 18485854 884712180 = (18485854, 884712180) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 197 63 63 29 260 3 32 cML_o3 rIL_o3 1050 3 0 18485854 884712180 = (18485854, 884712180) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 197 63 63 29 260 3 = (18485854, 884712180) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 63 + 260 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win11.lo win11.hi 1 (win11.ones 3) = true := by
  change rowCheck 2366 2450 1 ⟨145, 197, 63, 63, 29, 3, 47710⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win11.o4: S=156, D=212, w=68, t=68, u=30, g=4, A=28349
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 774, 803, 831, 858, 884, 909, 933, 956, 978, 999, 1019, 1038, 1056, 1073, 1089, 1104, 1118, 1131, 1143, 1154, 1164, 1173, 1181, 1188, 1194, 1199, 1203, 1206, 1208]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195]
private theorem hMF_o4 : cFastB 68 68 30 280 68 68 = 1209 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1209 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 68 68 30 280 (nmin (212 + 1) 68) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1209 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 212 68 68 30 = (216411, 26493623, 9466439) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 156 68 68 30 80 133 0 = 885367 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 156 68 68 30 80 53 885367 = 7023579 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 156 68 68 30 53 0 7023579 = 9811892 := by decide +kernel
private theorem hTR_o4 : triRankFastB 156 212 68 68 30 = 9811892 := by
  apply triRankFastB_of_chunk
  rw [show 212 + 1 = 80 + 133 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 133 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 212 68 68 30 280 4 34 cML_o4 rIL_o4 1209 40 308 0 0 = (1133251, 9074700) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 212 68 68 30 280 4 34 cML_o4 rIL_o4 1209 40 268 1133251 9074700 = (7336852, 88605606) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 212 68 68 30 280 4 34 cML_o4 rIL_o4 1209 40 228 7336852 88605606 = (14346415, 322890981) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 212 68 68 30 280 4 34 cML_o4 rIL_o4 1209 40 188 14346415 322890981 = (19517000, 688282478) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 212 68 68 30 280 4 34 cML_o4 rIL_o4 1209 40 148 19517000 688282478 = (22753220, 1043686678) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 212 68 68 30 280 4 34 cML_o4 rIL_o4 1209 40 108 22753220 1043686678 = (24096825, 1241394989) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 212 68 68 30 280 4 34 cML_o4 rIL_o4 1209 40 68 24096825 1241394989 = (24230350, 1265429918) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 212 68 68 30 280 4 34 cML_o4 rIL_o4 1209 40 28 24230350 1265429918 = (24230350, 1265429918) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 212 68 68 30 280 4 34 cML_o4 rIL_o4 1209 28 0 24230350 1265429918 = (24230350, 1265429918) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 212 68 68 30 280 4 = (24230350, 1265429918) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 68 + 280 = 40 + 308 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 308 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win11.lo win11.hi 1 (win11.ones 4) = true := by
  change rowCheck 2366 2450 1 ⟨156, 212, 68, 68, 30, 4, 28349⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win11.o5: S=164, D=223, w=72, t=72, u=33, g=5, A=38751
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 832, 864, 895, 925, 954, 982, 1009, 1035, 1060, 1084, 1107, 1129, 1150, 1170, 1189, 1207, 1224, 1240, 1255, 1269, 1282, 1294, 1305, 1315, 1324, 1332, 1339, 1345, 1350, 1354, 1357, 1359]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324]
private theorem hMF_o5 : cFastB 72 72 33 295 72 72 = 1360 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1360 = 36 := by decide +kernel
private theorem hML_o5 : buildCMid 72 72 33 295 (nmin (223 + 1) 72) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1360 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 223 72 72 33 = (255680, 32954500, 11880620) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 164 72 72 33 80 144 0 = 947748 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 164 72 72 33 80 64 947748 = 7630390 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 164 72 72 33 64 0 7630390 = 12158400 := by decide +kernel
private theorem hTR_o5 : triRankFastB 164 223 72 72 33 = 12158400 := by
  apply triRankFastB_of_chunk
  rw [show 223 + 1 = 80 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 144 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 223 72 72 33 295 5 36 cML_o5 rIL_o5 1360 40 327 0 0 = (1192751, 10741841) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 223 72 72 33 295 5 36 cML_o5 rIL_o5 1360 40 287 1192751 10741841 = (8019091, 102066142) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 223 72 72 33 295 5 36 cML_o5 rIL_o5 1360 40 247 8019091 102066142 = (16483179, 372317253) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 223 72 72 33 295 5 36 cML_o5 rIL_o5 1360 40 207 16483179 372317253 = (22920031, 812615315) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 223 72 72 33 295 5 36 cML_o5 rIL_o5 1360 40 167 22920031 812615315 = (27181351, 1271721835) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 223 72 72 33 295 5 36 cML_o5 rIL_o5 1360 40 127 27181351 1271721835 = (29278252, 1577550891) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 223 72 72 33 295 5 36 cML_o5 rIL_o5 1360 40 87 29278252 1577550891 = (29675242, 1649150475) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 223 72 72 33 295 5 36 cML_o5 rIL_o5 1360 40 47 29675242 1649150475 = (29675278, 1649158393) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 223 72 72 33 295 5 36 cML_o5 rIL_o5 1360 40 7 29675278 1649158393 = (29675278, 1649158393) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 223 72 72 33 295 5 36 cML_o5 rIL_o5 1360 7 0 29675278 1649158393 = (29675278, 1649158393) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 223 72 72 33 295 5 = (29675278, 1649158393) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 72 + 295 = 40 + 327 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 327 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win11.lo win11.hi 1 (win11.ones 5) = true := by
  change rowCheck 2366 2450 1 ⟨164, 223, 72, 72, 33, 5, 38751⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win11.o6: S=175, D=238, w=76, t=76, u=34, g=6, A=26671
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 910, 944, 977, 1009, 1040, 1070, 1099, 1127, 1154, 1180, 1205, 1229, 1252, 1274, 1295, 1315, 1334, 1352, 1369, 1385, 1400, 1414, 1427, 1439, 1450, 1460, 1469, 1477, 1484, 1490, 1495, 1499, 1502, 1504]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497]
private theorem hMF_o6 : cFastB 76 76 34 314 76 76 = 1505 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1505 = 38 := by decide +kernel
private theorem hML_o6 : buildCMid 76 76 34 314 (nmin (238 + 1) 76) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1505 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 238 76 76 34 = (302505, 41553050, 14817355) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 175 76 76 34 80 159 0 = 963505 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 175 76 76 34 80 79 963505 = 7959315 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 175 76 76 34 79 0 7959315 = 15371440 := by decide +kernel
private theorem hTR_o6 : triRankFastB 175 238 76 76 34 = 15371440 := by
  apply triRankFastB_of_chunk
  rw [show 238 + 1 = 80 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 159 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 238 76 76 34 314 6 38 cML_o6 rIL_o6 1505 40 350 0 0 = (1276051, 12765338) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 238 76 76 34 314 6 38 cML_o6 rIL_o6 1505 40 310 1276051 12765338 = (8783256, 118770399) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 238 76 76 34 314 6 38 cML_o6 rIL_o6 1505 40 270 8783256 118770399 = (19012072, 433464742) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 238 76 76 34 314 6 38 cML_o6 rIL_o6 1505 40 230 19012072 433464742 = (27050197, 967057579) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 238 76 76 34 314 6 38 cML_o6 rIL_o6 1505 40 190 27050197 967057579 = (32682537, 1563284099) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 238 76 76 34 314 6 38 cML_o6 rIL_o6 1505 40 150 32682537 1563284099 = (35907133, 2029812550) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 238 76 76 34 314 6 38 cML_o6 rIL_o6 1505 40 110 35907133 2029812550 = (36931583, 2215470444) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 238 76 76 34 314 6 38 cML_o6 rIL_o6 1505 40 70 36931583 2215470444 = (36969026, 2223520369) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 238 76 76 34 314 6 38 cML_o6 rIL_o6 1505 40 30 36969026 2223520369 = (36969026, 2223520369) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 238 76 76 34 314 6 38 cML_o6 rIL_o6 1505 30 0 36969026 2223520369 = (36969026, 2223520369) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 238 76 76 34 314 6 = (36969026, 2223520369) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 76 + 314 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win11.lo win11.hi 1 (win11.ones 6) = true := by
  change rowCheck 2366 2450 1 ⟨175, 238, 76, 76, 34, 6, 26671⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win11.o7: S=183, D=249, w=80, t=80, u=36, g=7, A=43484
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 962, 999, 1035, 1070, 1104, 1137, 1169, 1200, 1230, 1259, 1287, 1314, 1340, 1365, 1389, 1412, 1434, 1455, 1475, 1494, 1512, 1529, 1545, 1560, 1574, 1587, 1599, 1610, 1620, 1629, 1637, 1644, 1650, 1655, 1659, 1662, 1664]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638]
private theorem hMF_o7 : cFastB 80 80 36 329 80 80 = 1665 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1665 = 40 := by decide +kernel
private theorem hML_o7 : buildCMid 80 80 36 329 (nmin (249 + 1) 80) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1665 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 249 80 80 36 = (349650, 50289105, 18037500) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 183 80 80 36 80 170 0 = 1020590 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 183 80 80 36 80 90 1020590 = 8441769 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 183 80 80 36 80 10 8441769 = 18503439 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 183 80 80 36 10 0 18503439 = 18542214 := by decide +kernel
private theorem hTR_o7 : triRankFastB 183 249 80 80 36 = 18542214 := by
  apply triRankFastB_of_chunk
  rw [show 249 + 1 = 80 + 170 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 170 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 249 80 80 36 329 7 40 cML_o7 rIL_o7 1665 40 369 0 0 = (1335551, 14694279) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 249 80 80 36 329 7 40 cML_o7 rIL_o7 1665 40 329 1335551 14694279 = (9289611, 134102301) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 249 80 80 36 329 7 40 cML_o7 rIL_o7 1665 40 289 9289611 134102301 = (21294985, 488822373) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 249 80 80 36 329 7 40 cML_o7 rIL_o7 1665 40 249 21294985 488822373 = (30942052, 1107938310) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 249 80 80 36 329 7 40 cML_o7 rIL_o7 1665 40 209 30942052 1107938310 = (37931792, 1832479370) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 249 80 80 36 329 7 40 cML_o7 rIL_o7 1665 40 169 37931792 1832479370 = (42257532, 2450199630) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 249 80 80 36 329 7 40 cML_o7 rIL_o7 1665 40 129 42257532 2450199630 = (44013633, 2766814297) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 249 80 80 36 329 7 40 cML_o7 rIL_o7 1665 40 89 44013633 2766814297 = (44195818, 2805840272) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 249 80 80 36 329 7 40 cML_o7 rIL_o7 1665 40 49 44195818 2805840272 = (44195818, 2805840272) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 249 80 80 36 329 7 40 cML_o7 rIL_o7 1665 40 9 44195818 2805840272 = (44195818, 2805840272) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 249 80 80 36 329 7 40 cML_o7 rIL_o7 1665 9 0 44195818 2805840272 = (44195818, 2805840272) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 249 80 80 36 329 7 = (44195818, 2805840272) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 80 + 329 = 40 + 369 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 369 = 40 + 329 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 329 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win11.lo win11.hi 1 (win11.ones 7) = true := by
  change rowCheck 2366 2450 1 ⟨183, 249, 80, 80, 36, 7, 43484⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win11.o8: S=192, D=261, w=84, t=84, u=38, g=8, A=37996
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1092, 1130, 1167, 1203, 1238, 1272, 1305, 1337, 1368, 1398, 1427, 1455, 1482, 1508, 1533, 1557, 1580, 1602, 1623, 1643, 1662, 1680, 1697, 1713, 1728, 1742, 1755, 1767, 1778, 1788, 1797, 1805, 1812, 1818, 1823, 1827, 1830, 1832]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828]
private theorem hMF_o8 : cFastB 84 84 38 345 84 84 = 1833 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1833 = 42 := by decide +kernel
private theorem hML_o8 : buildCMid 84 84 38 345 (nmin (261 + 1) 84) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1833 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 261 84 84 38 = (403260, 60809164, 21855808) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 192 84 84 38 80 182 0 = 1078650 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 192 84 84 38 80 102 1078650 = 8915734 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 192 84 84 38 80 22 8915734 = 22096320 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 192 84 84 38 22 0 22096320 = 22453050 := by decide +kernel
private theorem hTR_o8 : triRankFastB 192 261 84 84 38 = 22453050 := by
  apply triRankFastB_of_chunk
  rw [show 261 + 1 = 80 + 182 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 182 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 261 84 84 38 345 8 42 cML_o8 rIL_o8 1833 40 389 0 0 = (1401001, 16813459) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 261 84 84 38 345 8 42 cML_o8 rIL_o8 1833 40 349 1401001 16813459 = (9792223, 150993120) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 261 84 84 38 345 8 42 cML_o8 rIL_o8 1833 40 309 9792223 150993120 = (23756998, 549839127) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 261 84 84 38 345 8 42 cML_o8 rIL_o8 1833 40 269 23756998 549839127 = (35280034, 1264169274) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 261 84 84 38 345 8 42 cML_o8 rIL_o8 1833 40 229 35280034 1264169274 = (43885894, 2136836174) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 261 84 84 38 345 8 42 cML_o8 rIL_o8 1833 40 189 43885894 2136836174 = (49558954, 2935443874) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 261 84 84 38 345 8 42 cML_o8 rIL_o8 1833 40 149 49558954 2935443874 = (52327584, 3431022645) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 261 84 84 38 345 8 42 cML_o8 rIL_o8 1833 40 109 52327584 3431022645 = (52878484, 3549209353) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 261 84 84 38 345 8 42 cML_o8 rIL_o8 1833 40 69 52878484 3549209353 = (52878970, 3549332792) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 261 84 84 38 345 8 42 cML_o8 rIL_o8 1833 40 29 52878970 3549332792 = (52878970, 3549332792) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 261 84 84 38 345 8 42 cML_o8 rIL_o8 1833 29 0 52878970 3549332792 = (52878970, 3549332792) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 261 84 84 38 345 8 = (52878970, 3549332792) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 84 + 345 = 40 + 389 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 389 = 40 + 349 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 349 = 40 + 309 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 309 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win11.lo win11.hi 1 (win11.ones 8) = true := by
  change rowCheck 2366 2450 1 ⟨192, 261, 84, 84, 38, 8, 37996⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win11.o9: S=152, D=206, w=67, t=67, u=30, g=1, A=796
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 743, 772, 800, 827, 853, 878, 902, 925, 947, 968, 988, 1007, 1025, 1042, 1058, 1073, 1087, 1100, 1112, 1123, 1133, 1142, 1150, 1157, 1163, 1168, 1172, 1175, 1177]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153]
private theorem hMF_o9 : cFastB 67 67 30 273 67 67 = 1178 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1178 = 34 := by decide +kernel
private theorem hML_o9 : buildCMid 67 67 30 273 (nmin (206 + 1) 67) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1178 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 206 67 67 30 = (204383, 24356917, 8816121) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 152 67 67 30 80 127 0 = 916329 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 152 67 67 30 80 47 916329 = 6983979 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 152 67 67 30 47 0 6983979 = 9041423 := by decide +kernel
private theorem hTR_o9 : triRankFastB 152 206 67 67 30 = 9041423 := by
  apply triRankFastB_of_chunk
  rw [show 206 + 1 = 80 + 127 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 127 = 80 + 47 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 206 67 67 30 273 1 34 cML_o9 rIL_o9 1178 40 300 0 0 = (1115401, 5586180) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 206 67 67 30 273 1 34 cML_o9 rIL_o9 1178 40 260 1115401 5586180 = (7160230, 64281218) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 206 67 67 30 273 1 34 cML_o9 rIL_o9 1178 40 220 7160230 64281218 = (13982161, 256531815) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 206 67 67 30 273 1 34 cML_o9 rIL_o9 1178 40 180 13982161 256531815 = (19067760, 582380845) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 206 67 67 30 273 1 34 cML_o9 rIL_o9 1178 40 140 19067760 582380845 = (22269040, 912664985) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 206 67 67 30 273 1 34 cML_o9 rIL_o9 1178 40 100 22269040 912664985 = (23626949, 1103384270) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 206 67 67 30 273 1 34 cML_o9 rIL_o9 1178 40 60 23626949 1103384270 = (23774604, 1128951829) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 206 67 67 30 273 1 34 cML_o9 rIL_o9 1178 40 20 23774604 1128951829 = (23774604, 1128951829) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 206 67 67 30 273 1 34 cML_o9 rIL_o9 1178 20 0 23774604 1128951829 = (23774604, 1128951829) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 206 67 67 30 273 1 = (23774604, 1128951829) := by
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
private theorem row_o9_ok : rowCheck win11.lo win11.hi 1 (win11.ones 9) = true := by
  change rowCheck 2366 2450 1 ⟨152, 206, 67, 67, 30, 1, 796⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win11.h0: S=44, D=60, w=18, t=18, u=8, g=1, A=81
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 71, 78, 84, 89, 93, 96, 98]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem hMF_h0 : cFastB 18 18 8 78 18 18 = 99 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 99 = 9 := by decide +kernel
private theorem hML_h0 : buildCMid 18 18 8 78 (nmin (60 + 1) 18) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 99 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 60 18 18 8 = (5148, 176781, 59034) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 44 18 18 8 61 0 0 = 67274 := by decide +kernel
private theorem hTR_h0 : triRankFastB 44 60 18 18 8 = 67274 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 60 18 18 8 78 1 9 cML_h0 rIL_h0 99 40 56 0 0 = (119148, 1069640) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 60 18 18 8 78 1 9 cML_h0 rIL_h0 99 40 16 119148 1069640 = (164126, 2528889) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 60 18 18 8 78 1 9 cML_h0 rIL_h0 99 16 0 164126 2528889 = (164126, 2528889) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 60 18 18 8 78 1 = (164126, 2528889) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 18 + 78 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win11.lo win11.hi 2 (win11.h0) = true := by
  change rowCheck 2366 2450 2 ⟨44, 60, 18, 18, 8, 1, 81⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win11.h1: S=126, D=171, w=55, t=55, u=26, g=16, A=169
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782]
private theorem hMF_h1 : cFastB 55 55 26 226 55 55 = 810 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 55 55 26 226 (nmin (171 + 1) 55) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 810 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 171 55 55 26 = (117045, 11561805, 4157118) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 126 55 55 26 80 92 0 = 751904 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 126 55 55 26 80 12 751904 = 4254822 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 126 55 55 26 12 0 4254822 = 4297683 := by decide +kernel
private theorem hTR_h1 : triRankFastB 126 171 55 55 26 = 4297683 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 171 55 55 26 226 16 28 cML_h1 rIL_h1 810 40 241 0 0 = (817901, 16375245) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 171 55 55 26 226 16 28 cML_h1 rIL_h1 810 40 201 817901 16375245 = (4196885, 117709251) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 171 55 55 26 226 16 28 cML_h1 rIL_h1 810 40 161 4196885 117709251 = (6728325, 282315311) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 171 55 55 26 226 16 28 cML_h1 rIL_h1 810 40 121 6728325 282315311 = (7963804, 410328654) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 171 55 55 26 226 16 28 cML_h1 rIL_h1 810 40 81 7963804 410328654 = (8128817, 432943746) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 171 55 55 26 226 16 28 cML_h1 rIL_h1 810 40 41 8128817 432943746 = (8128817, 432943746) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 171 55 55 26 226 16 28 cML_h1 rIL_h1 810 40 1 8128817 432943746 = (8128817, 432943746) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 171 55 55 26 226 16 28 cML_h1 rIL_h1 810 1 0 8128817 432943746 = (8128817, 432943746) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 171 55 55 26 226 16 = (8128817, 432943746) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 55 + 226 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win11.lo win11.hi 2 (win11.h1) = true := by
  change rowCheck 2366 2450 2 ⟨126, 171, 55, 55, 26, 16, 169⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win11_ok : windowCheck win11 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
