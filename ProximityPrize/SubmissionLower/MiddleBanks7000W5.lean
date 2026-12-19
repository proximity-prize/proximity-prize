import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win5.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=26311
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591, 593]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576]
private theorem hMF_o0 : cFastB 47 47 21 194 47 47 = 594 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 594 = 24 := by decide +kernel
private theorem hML_o0 : buildCMid 47 47 21 194 (nmin (147 + 1) 47) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 594 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 147 47 47 21 = (73953, 6274521, 2233968) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 108 47 47 21 80 68 0 = 635134 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 108 47 47 21 68 0 635134 = 2323843 := by decide +kernel
private theorem hTR_o0 : triRankFastB 108 147 47 47 21 = 2323843 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 201 0 0 = (770301, 3099717) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 161 770301 3099717 = (3353636, 36429657) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 121 3353636 36429657 = (5217920, 118765777) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 81 5217920 118765777 = (6133624, 193988405) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 41 6133624 193988405 = (6273670, 210007311) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 1 6273670 210007311 = (6273670, 210007311) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 1 0 6273670 210007311 = (6273670, 210007311) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 147 47 47 21 194 0 = (6273670, 210007311) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 47 + 194 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  exact hPK_o0_6
private theorem row_o0_ok : rowCheck win5.lo win5.hi 1 (win5.ones 0) = true := by
  change rowCheck 2201 2400 1 ⟨108, 147, 47, 47, 21, 0, 26311⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win5.o1: S=119, D=162, w=51, t=51, u=23, g=1, A=60035
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673]
private theorem hMF_o1 : cFastB 51 51 23 213 51 51 = 696 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 696 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 51 51 23 213 (nmin (162 + 1) 51) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 696 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 162 51 51 23 = (95700, 8930840, 3142580) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 119 51 51 23 80 83 0 = 665666 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 119 51 51 23 80 3 665666 = 3317836 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 119 51 51 23 3 0 3317836 = 3319011 := by decide +kernel
private theorem hTR_o1 : triRankFastB 119 162 51 51 23 = 3319011 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 162 51 51 23 213 1 26 cML_o1 rIL_o1 696 40 224 0 0 = (853601, 4284264) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 162 51 51 23 213 1 26 cML_o1 rIL_o1 696 40 184 853601 4284264 = (4139355, 46840838) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 162 51 51 23 213 1 26 cML_o1 rIL_o1 696 40 144 4139355 46840838 = (6736118, 157660258) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 162 51 51 23 213 1 26 cML_o1 rIL_o1 696 40 104 6736118 157660258 = (8222798, 278512098) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 162 51 51 23 213 1 26 cML_o1 rIL_o1 696 40 64 8222798 278512098 = (8658217, 329282331) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 162 51 51 23 213 1 26 cML_o1 rIL_o1 696 40 24 8658217 329282331 = (8663572, 330077822) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 162 51 51 23 213 1 26 cML_o1 rIL_o1 696 24 0 8663572 330077822 = (8663572, 330077822) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 162 51 51 23 213 1 = (8663572, 330077822) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 51 + 213 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win5.lo win5.hi 1 (win5.ones 1) = true := by
  change rowCheck 2201 2400 1 ⟨119, 162, 51, 51, 23, 1, 60035⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win5.o2: S=130, D=177, w=55, t=55, u=26, g=2, A=80045
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803]
private theorem hMF_o2 : cFastB 55 55 26 232 55 55 = 810 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 55 55 26 232 (nmin (177 + 1) 55) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 810 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 177 55 55 26 = (121905, 12409875, 4334292) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 130 55 55 26 80 98 0 = 696324 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 130 55 55 26 80 18 696324 = 4491384 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 130 55 55 26 18 0 4491384 = 4625049 := by decide +kernel
private theorem hTR_o2 : triRankFastB 130 177 55 55 26 = 4625049 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 177 55 55 26 232 2 28 cML_o2 rIL_o2 810 40 247 0 0 = (936901, 5635411) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 177 55 55 26 232 2 28 cML_o2 rIL_o2 810 40 207 936901 5635411 = (4998741, 58560404) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 177 55 55 26 232 2 28 cML_o2 rIL_o2 810 40 167 4998741 58560404 = (8506374, 202202384) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 177 55 55 26 232 2 28 cML_o2 rIL_o2 810 40 127 8506374 202202384 = (10727214, 379318444) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 177 55 55 26 232 2 28 cML_o2 rIL_o2 810 40 87 10727214 379318444 = (11665842, 489142986) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 177 55 55 26 232 2 28 cML_o2 rIL_o2 810 40 47 11665842 489142986 = (11750752, 501766645) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 177 55 55 26 232 2 28 cML_o2 rIL_o2 810 40 7 11750752 501766645 = (11750752, 501766645) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 177 55 55 26 232 2 28 cML_o2 rIL_o2 810 7 0 11750752 501766645 = (11750752, 501766645) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 177 55 55 26 232 2 = (11750752, 501766645) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 55 + 232 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win5.lo win5.hi 1 (win5.ones 2) = true := by
  change rowCheck 2201 2400 1 ⟨130, 177, 55, 55, 26, 2, 80045⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win5.o3: S=137, D=186, w=60, t=60, u=29, g=3, A=76978
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 554, 582, 609, 635, 660, 684, 707, 729, 750, 770, 789, 807, 824, 840, 855, 869, 882, 894, 905, 915, 924, 932, 939, 945, 950, 954, 957, 959]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943]
private theorem hMF_o3 : cFastB 60 60 29 246 60 60 = 960 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 960 = 30 := by decide +kernel
private theorem hML_o3 : buildCMid 60 60 29 246 (nmin (186 + 1) 60) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 960 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 186 60 60 29 = (150720, 16200880, 5847565) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 137 60 60 29 80 107 0 = 816425 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 137 60 60 29 80 27 816425 = 5578025 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 137 60 60 29 27 0 5578025 = 6007370 := by decide +kernel
private theorem hTR_o3 : triRankFastB 137 186 60 60 29 = 6007370 := by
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
private theorem row_o3_ok : rowCheck win5.lo win5.hi 1 (win5.ones 3) = true := by
  change rowCheck 2201 2400 1 ⟨137, 186, 60, 60, 29, 3, 76978⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win5.o4: S=146, D=199, w=64, t=64, u=31, g=4, A=58015
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 623, 653, 682, 710, 737, 763, 788, 812, 835, 857, 878, 898, 917, 935, 952, 968, 983, 997, 1010, 1022, 1033, 1043, 1052, 1060, 1067, 1073, 1078, 1082, 1085, 1087]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059]
private theorem hMF_o4 : cFastB 64 64 31 263 64 64 = 1088 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1088 = 32 := by decide +kernel
private theorem hML_o4 : buildCMid 64 64 31 263 (nmin (199 + 1) 64) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1088 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 199 64 64 31 = (182784, 21012816, 7568160) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 146 64 64 31 80 120 0 = 841075 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 146 64 64 31 80 40 841075 = 6402225 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 146 64 64 31 40 0 6402225 = 7723403 := by decide +kernel
private theorem hTR_o4 : triRankFastB 146 199 64 64 31 = 7723403 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 199 64 64 31 263 4 32 cML_o4 rIL_o4 1088 40 287 0 0 = (1055901, 8457993) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 199 64 64 31 263 4 32 cML_o4 rIL_o4 1088 40 247 1055901 8457993 = (6544971, 81776455) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 199 64 64 31 263 4 32 cML_o4 rIL_o4 1088 40 207 6544971 81776455 = (12226062, 289634889) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 199 64 64 31 263 4 32 cML_o4 rIL_o4 1088 40 167 12226062 289634889 = (16212982, 587639409) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 199 64 64 31 263 4 32 cML_o4 rIL_o4 1088 40 127 16212982 587639409 = (18459141, 842516433) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 199 64 64 31 263 4 32 cML_o4 rIL_o4 1088 40 87 18459141 842516433 = (19108781, 939427376) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 199 64 64 31 263 4 32 cML_o4 rIL_o4 1088 40 47 19108781 939427376 = (19120061, 941484503) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 199 64 64 31 263 4 32 cML_o4 rIL_o4 1088 40 7 19120061 941484503 = (19120061, 941484503) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 199 64 64 31 263 4 32 cML_o4 rIL_o4 1088 7 0 19120061 941484503 = (19120061, 941484503) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 199 64 64 31 263 4 = (19120061, 941484503) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 64 + 263 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win5.lo win5.hi 1 (win5.ones 4) = true := by
  change rowCheck 2201 2400 1 ⟨146, 199, 64, 64, 31, 4, 58015⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win5.o5: S=157, D=214, w=67, t=67, u=32, g=5, A=68763
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 692, 723, 753, 782, 810, 837, 863, 888, 912, 935, 957, 978, 998, 1017, 1035, 1052, 1068, 1083, 1097, 1110, 1122, 1133, 1143, 1152, 1160, 1167, 1173, 1178, 1182, 1185, 1187]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180]
private theorem hMF_o5 : cFastB 67 67 32 281 67 67 = 1188 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1188 = 34 := by decide +kernel
private theorem hML_o5 : buildCMid 67 67 32 281 (nmin (214 + 1) 67) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1188 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 214 67 67 32 = (215622, 26565264, 9351276) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 157 67 67 32 80 135 0 = 824460 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 157 67 67 32 80 55 824460 = 6792728 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 157 67 67 32 55 0 6792728 = 9839445 := by decide +kernel
private theorem hTR_o5 : triRankFastB 157 214 67 67 32 = 9839445 := by
  apply triRankFastB_of_chunk
  rw [show 214 + 1 = 80 + 135 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 135 = 80 + 55 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 214 67 67 32 281 5 34 cML_o5 rIL_o5 1188 40 308 0 0 = (1139201, 10261340) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 214 67 67 32 281 5 34 cML_o5 rIL_o5 1188 40 268 1139201 10261340 = (7343795, 96846114) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 214 67 67 32 281 5 34 cML_o5 rIL_o5 1188 40 228 7343795 96846114 = (14227436, 344201708) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 214 67 67 32 281 5 34 cML_o5 rIL_o5 1188 40 188 14227436 344201708 = (19276556, 717097268) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 214 67 67 32 281 5 34 cML_o5 rIL_o5 1188 40 148 19276556 717097268 = (22424876, 1072895228) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 214 67 67 32 281 5 34 cML_o5 rIL_o5 1188 40 108 22424876 1072895228 = (23712566, 1266417141) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 214 67 67 32 281 5 34 cML_o5 rIL_o5 1188 40 68 23712566 1266417141 = (23830964, 1288084456) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 214 67 67 32 281 5 34 cML_o5 rIL_o5 1188 40 28 23830964 1288084456 = (23830964, 1288084456) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 214 67 67 32 281 5 34 cML_o5 rIL_o5 1188 28 0 23830964 1288084456 = (23830964, 1288084456) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 214 67 67 32 281 5 = (23830964, 1288084456) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 67 + 281 = 40 + 308 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 308 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win5.lo win5.hi 1 (win5.ones 5) = true := by
  change rowCheck 2201 2400 1 ⟨157, 214, 67, 67, 32, 5, 68763⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win5.o6: S=169, D=230, w=72, t=72, u=35, g=6, A=8389
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 773, 807, 840, 872, 903, 933, 962, 990, 1017, 1043, 1068, 1092, 1115, 1137, 1158, 1178, 1197, 1215, 1232, 1248, 1263, 1277, 1290, 1302, 1313, 1323, 1332, 1340, 1347, 1353, 1358, 1362, 1365, 1367]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343]
private theorem hMF_o6 : cFastB 72 72 35 302 72 72 = 1368 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1368 = 36 := by decide +kernel
private theorem hML_o6 : buildCMid 72 72 35 302 (nmin (230 + 1) 72) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1368 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 230 72 72 35 = (266760, 35323014, 12444378) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 169 72 72 35 80 151 0 = 883445 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 169 72 72 35 80 71 883445 = 7415409 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 169 72 72 35 71 0 7415409 = 13125653 := by decide +kernel
private theorem hTR_o6 : triRankFastB 169 230 72 72 35 = 13125653 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 80 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 151 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 334 0 0 = (1228451, 12290626) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 294 1228451 12290626 = (8296633, 113870073) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 254 8296633 113870073 = (17104126, 409325240) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 214 17104126 409325240 = (23849240, 885126364) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 174 23849240 885126364 = (28405760, 1386162564) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 134 28405760 1386162564 = (30777246, 1737995512) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 94 30777246 1737995512 = (31317156, 1837104529) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 54 31317156 1837104529 = (31318965, 1837502275) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 14 31318965 1837502275 = (31318965, 1837502275) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 14 0 31318965 1837502275 = (31318965, 1837502275) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 230 72 72 35 302 6 = (31318965, 1837502275) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 72 + 302 = 40 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 334 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win5.lo win5.hi 1 (win5.ones 6) = true := by
  change rowCheck 2201 2400 1 ⟨169, 230, 72, 72, 35, 6, 8389⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win5.o7: S=181, D=246, w=77, t=77, u=37, g=7, A=5025
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 892, 928, 963, 997, 1030, 1062, 1093, 1123, 1152, 1180, 1207, 1233, 1258, 1282, 1305, 1327, 1348, 1368, 1387, 1405, 1422, 1438, 1453, 1467, 1480, 1492, 1503, 1513, 1522, 1530, 1537, 1543, 1548, 1552, 1555, 1557]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556]
private theorem hMF_o7 : cFastB 77 77 37 323 77 77 = 1558 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1558 = 39 := by decide +kernel
private theorem hML_o7 : buildCMid 77 77 37 323 (nmin (246 + 1) 77) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1558 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 246 77 77 37 = (324843, 46006182, 16205100) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 181 77 77 37 80 167 0 = 940829 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 181 77 77 37 80 87 940829 = 7968022 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 181 77 77 37 80 7 7968022 = 17129037 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 181 77 77 37 7 0 17129037 = 17143863 := by decide +kernel
private theorem hTR_o7 : triRankFastB 181 246 77 77 37 = 17143863 := by
  apply triRankFastB_of_chunk
  rw [show 246 + 1 = 80 + 167 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 167 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 360 0 0 = (1317701, 14498412) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 320 1317701 14498412 = (9137451, 132154387) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 280 9137451 132154387 = (20153631, 478292346) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 240 20153631 478292346 = (28893314, 1065900935) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 200 28893314 1065900935 = (35142314, 1733124955) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 160 35142314 1733124955 = (38898514, 2280808175) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 120 38898514 2280808175 = (40286164, 2534616377) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 80 40286164 2534616377 = (40383950, 2555779242) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 40 40383950 2555779242 = (40383950, 2555779242) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 0 40383950 2555779242 = (40383950, 2555779242) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 246 77 77 37 323 7 = (40383950, 2555779242) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 77 + 323 = 40 + 360 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 360 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win5.lo win5.hi 1 (win5.ones 7) = true := by
  change rowCheck 2201 2400 1 ⟨181, 246, 77, 77, 37, 7, 5025⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win5.o8: S=181, D=246, w=79, t=79, u=35, g=8, A=196122
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1025, 1059, 1092, 1124, 1155, 1185, 1214, 1242, 1269, 1295, 1320, 1344, 1367, 1389, 1410, 1430, 1449, 1467, 1484, 1500, 1515, 1529, 1542, 1554, 1565, 1575, 1584, 1592, 1599, 1605, 1610, 1614, 1617, 1619]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614]
private theorem hMF_o8 : cFastB 79 79 35 325 79 79 = 1620 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1620 = 40 := by decide +kernel
private theorem hML_o8 : buildCMid 79 79 35 325 (nmin (246 + 1) 79) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1620 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 246 79 79 35 = (336150, 47761380, 17100210) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 181 79 79 35 80 167 0 = 1013064 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 181 79 79 35 80 87 1013064 = 8338440 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 181 79 79 35 80 7 8338440 = 17646984 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 181 79 79 35 7 0 17646984 = 17661810 := by decide +kernel
private theorem hTR_o8 : triRankFastB 181 246 79 79 35 = 17661810 := by
  apply triRankFastB_of_chunk
  rw [show 246 + 1 = 80 + 167 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 167 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 364 0 0 = (1311751, 15744874) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 324 1311751 15744874 = (9101801, 140633153) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 284 9101801 140633153 = (20472286, 501993803) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 244 20472286 501993803 = (29488471, 1109541869) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 204 29488471 1109541869 = (35915471, 1796739069) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 164 35915471 1796739069 = (39750472, 2356576437) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 124 39750472 2356576437 = (41135592, 2610291881) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 84 41135592 2610291881 = (41225906, 2629890416) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 44 41225906 2629890416 = (41225906, 2629890416) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 4 41225906 2629890416 = (41225906, 2629890416) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 4 0 41225906 2629890416 = (41225906, 2629890416) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 246 79 79 35 325 8 = (41225906, 2629890416) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 79 + 325 = 40 + 364 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 364 = 40 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 324 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win5.lo win5.hi 1 (win5.ones 8) = true := by
  change rowCheck 2201 2400 1 ⟨181, 246, 79, 79, 35, 8, 196122⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win5.o9: S=141, D=192, w=61, t=61, u=28, g=1, A=795
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 608, 635, 661, 686, 710, 733, 755, 776, 796, 815, 833, 850, 866, 881, 895, 908, 920, 931, 941, 950, 958, 965, 971, 976, 980, 983, 985]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958]
private theorem hMF_o9 : cFastB 61 61 28 253 61 61 = 986 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 986 = 31 := by decide +kernel
private theorem hML_o9 : buildCMid 61 61 28 253 (nmin (192 + 1) 61) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 986 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 192 61 61 28 = (160225, 17743070, 6306340) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 141 61 61 28 80 113 0 = 787539 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 141 61 61 28 80 33 787539 = 5799305 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 141 61 61 28 33 0 5799305 = 6562875 := by decide +kernel
private theorem hTR_o9 : triRankFastB 141 192 61 61 28 = 6562875 := by
  apply triRankFastB_of_chunk
  rw [show 192 + 1 = 80 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 113 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 192 61 61 28 253 1 31 cML_o9 rIL_o9 986 40 274 0 0 = (1032101, 5171934) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 192 61 61 28 253 1 31 cML_o9 rIL_o9 986 40 234 1032101 5171934 = (6137371, 58806180) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 192 61 61 28 253 1 31 cML_o9 rIL_o9 986 40 194 6137371 58806180 = (11212988, 225926484) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 192 61 61 28 253 1 31 cML_o9 rIL_o9 986 40 154 11212988 225926484 = (14764868, 477003624) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 192 61 61 28 253 1 31 cML_o9 rIL_o9 986 40 114 14764868 477003624 = (16739432, 692804652) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 192 61 61 28 253 1 31 cML_o9 rIL_o9 986 40 74 16739432 692804652 = (17284252, 771571089) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 192 61 61 28 253 1 31 cML_o9 rIL_o9 986 40 34 17284252 771571089 = (17290707, 772718386) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 192 61 61 28 253 1 31 cML_o9 rIL_o9 986 34 0 17290707 772718386 = (17290707, 772718386) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 192 61 61 28 253 1 = (17290707, 772718386) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 61 + 253 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win5.lo win5.hi 1 (win5.ones 9) = true := by
  change rowCheck 2201 2400 1 ⟨141, 192, 61, 61, 28, 1, 795⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win5.h0: S=47, D=64, w=20, t=20, u=10, g=1, A=75
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 76, 85, 93, 100, 106, 111, 115, 118, 120]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118]
private theorem hMF_h0 : cFastB 20 20 10 84 20 20 = 121 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 121 = 11 := by decide +kernel
private theorem hML_h0 : buildCMid 20 20 10 84 (nmin (64 + 1) 20) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 121 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 64 20 20 10 = (6655, 245025, 85305) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 47 20 20 10 65 0 0 = 92319 := by decide +kernel
private theorem hTR_h0 : triRankFastB 47 64 20 20 10 = 92319 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 64 20 20 10 84 1 11 cML_h0 rIL_h0 121 40 64 0 0 = (152069, 1250529) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 64 20 20 10 84 1 11 cML_h0 rIL_h0 121 40 24 152069 1250529 = (228369, 3681914) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 64 20 20 10 84 1 11 cML_h0 rIL_h0 121 24 0 228369 3681914 = (228389, 3683153) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 64 20 20 10 84 1 = (228389, 3683153) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 20 + 84 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win5.lo win5.hi 2 (win5.h0) = true := by
  change rowCheck 2201 2400 2 ⟨47, 64, 20, 20, 10, 1, 75⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win5.h1: S=119, D=162, w=52, t=52, u=25, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 428, 452, 475, 497, 518, 538, 557, 575, 592, 608, 623, 637, 650, 662, 673, 683, 692, 700, 707, 713, 718, 722, 725, 727]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696]
private theorem hMF_h1 : cFastB 52 52 25 214 52 52 = 728 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 728 = 26 := by decide +kernel
private theorem hML_h1 : buildCMid 52 52 25 214 (nmin (162 + 1) 52) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 728 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 162 52 52 25 = (99736, 9330958, 3350659) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 119 52 52 25 80 83 0 = 704193 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 119 52 52 25 80 3 704193 = 3445759 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 119 52 52 25 3 0 3445759 = 3446934 := by decide +kernel
private theorem hTR_h1 : triRankFastB 119 162 52 52 25 = 3446934 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 162 52 52 25 214 15 26 cML_h1 rIL_h1 728 40 226 0 0 = (770301, 14654232) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 162 52 52 25 214 15 26 cML_h1 rIL_h1 728 40 186 770301 14654232 = (3675516, 102730430) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 162 52 52 25 214 15 26 cML_h1 rIL_h1 728 40 146 3675516 102730430 = (5683676, 236207150) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 162 52 52 25 214 15 26 cML_h1 rIL_h1 728 40 106 5683676 236207150 = (6528821, 324379740) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 162 52 52 25 214 15 26 cML_h1 rIL_h1 728 40 66 6528821 324379740 = (6582192, 331684818) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 162 52 52 25 214 15 26 cML_h1 rIL_h1 728 40 26 6582192 331684818 = (6582192, 331684818) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 162 52 52 25 214 15 26 cML_h1 rIL_h1 728 26 0 6582192 331684818 = (6582192, 331684818) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 162 52 52 25 214 15 = (6582192, 331684818) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 52 + 214 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win5.lo win5.hi 2 (win5.h1) = true := by
  change rowCheck 2201 2400 2 ⟨119, 162, 52, 52, 25, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win5_ok : windowCheck win5 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
