import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

def win2 : WindowCert :=
  { lo := 1971, hi := 2100
    ones := ![
    ⟨98, 133, 42, 41, 18, 0, 40126⟩,
    ⟨106, 144, 45, 44, 20, 1, 52915⟩,
    ⟨117, 159, 50, 49, 23, 2, 2303⟩,
    ⟨130, 177, 56, 55, 25, 3, 1198⟩,
    ⟨153, 208, 66, 65, 29, 4, 659⟩,
    ⟨153, 208, 66, 64, 29, 5, 934⟩,
    ⟨140, 190, 61, 61, 27, 6, 13452⟩,
    ⟨147, 200, 64, 63, 28, 7, 12370⟩,
    ⟨176, 239, 77, 76, 34, 12, 13637⟩
    ]
    h0 := ⟨46, 63, 19, 18, 8, 1, 85⟩
    h1 := ⟨137, 186, 60, 60, 27, 20, 167⟩ }

-- Window 2, o0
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
private theorem row_o0_ok : rowCheck win2.lo win2.hi 1 (win2.ones 0) = true := by
  change rowCheck 1971 2100 1 ⟨98, 133, 42, 41, 18, 0, 40126⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Window 2, o1
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526]
private theorem hMF_o1 : cFastB 45 44 20 189 44 45 = 545 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 545 = 23 := by decide +kernel
private theorem hML_o1 : buildCMid 45 44 20 189 (nmin (144 + 1) 44) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 545 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 144 45 44 20 = (66785, 5533360, 1929880) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 106 45 44 20 80 65 0 = 593978 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 106 45 44 20 65 0 593978 = 2074438 := by decide +kernel
private theorem hTR_o1 : triRankFastB 106 144 45 44 20 = 2074438 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 144 45 44 20 189 1 23 cML_o1 rIL_o1 545 40 194 0 0 = (746501, 3751662) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 144 45 44 20 189 1 23 cML_o1 rIL_o1 545 40 154 746501 3751662 = (3041027, 39199317) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 144 45 44 20 189 1 23 cML_o1 rIL_o1 545 40 114 3041027 39199317 = (4597049, 115629254) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 144 45 44 20 189 1 23 cML_o1 rIL_o1 545 40 74 4597049 115629254 = (5283989, 175119112) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 144 45 44 20 189 1 23 cML_o1 rIL_o1 545 40 34 5283989 175119112 = (5348469, 182704372) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 144 45 44 20 189 1 23 cML_o1 rIL_o1 545 34 0 5348469 182704372 = (5348469, 182704372) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 144 45 44 20 189 1 = (5348469, 182704372) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 45 + 189 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win2.lo win2.hi 1 (win2.ones 1) = true := by
  change rowCheck 1971 2100 1 ⟨106, 144, 45, 44, 20, 1, 52915⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Window 2, o2
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667]
private theorem hMF_o2 : cFastB 50 49 23 209 49 50 = 671 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 671 = 25 := by decide +kernel
private theorem hML_o2 : buildCMid 50 49 23 209 (nmin (159 + 1) 49) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 671 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 159 50 49 23 = (90610, 8296721, 2919232) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 117 50 49 23 80 80 0 = 659267 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 117 50 49 23 80 0 659267 = 3098711 := by decide +kernel
private theorem hTR_o2 : triRankFastB 117 159 50 49 23 = 3098711 := by
  apply triRankFastB_of_chunk
  rw [show 159 + 1 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 159 50 49 23 209 2 25 cML_o2 rIL_o2 671 40 219 0 0 = (829801, 4995709) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 159 50 49 23 209 2 25 cML_o2 rIL_o2 671 40 179 829801 4995709 = (3910842, 50399034) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 159 50 49 23 209 2 25 cML_o2 rIL_o2 671 40 139 3910842 50399034 = (6249727, 158526154) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 159 50 49 23 209 2 25 cML_o2 rIL_o2 671 40 99 6249727 158526154 = (7516272, 265837274) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 159 50 49 23 209 2 25 cML_o2 rIL_o2 671 40 59 7516272 265837274 = (7810952, 300869960) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 159 50 49 23 209 2 25 cML_o2 rIL_o2 671 40 19 7810952 300869960 = (7811248, 300915312) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 159 50 49 23 209 2 25 cML_o2 rIL_o2 671 19 0 7811248 300915312 = (7811248, 300915312) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 159 50 49 23 209 2 = (7811248, 300915312) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 50 + 209 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win2.lo win2.hi 1 (win2.ones 2) = true := by
  change rowCheck 1971 2100 1 ⟨117, 159, 50, 49, 23, 2, 2303⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Window 2, o3
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823]
private theorem hMF_o3 : cFastB 56 55 25 233 55 56 = 831 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 831 = 28 := by decide +kernel
private theorem hML_o3 : buildCMid 56 55 25 233 (nmin (177 + 1) 55) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 831 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 177 56 55 25 = (124678, 12718923, 4491090) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 130 56 55 25 80 98 0 = 723020 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 130 56 55 25 80 18 723020 = 4582986 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 130 56 55 25 18 0 4582986 = 4716651 := by decide +kernel
private theorem hTR_o3 : triRankFastB 130 177 56 55 25 = 4716651 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 177 56 55 25 233 3 28 cML_o3 rIL_o3 831 40 249 0 0 = (930951, 6530823) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 177 56 55 25 233 3 28 cML_o3 rIL_o3 831 40 209 930951 6530823 = (5018873, 64237840) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 177 56 55 25 233 3 28 cML_o3 rIL_o3 831 40 169 5018873 64237840 = (8553107, 214170000) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 177 56 55 25 233 3 28 cML_o3 rIL_o3 831 40 129 8553107 214170000 = (10766047, 393969220) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 177 56 55 25 233 3 28 cML_o3 rIL_o3 831 40 89 10766047 393969220 = (11667322, 500658492) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 177 56 55 25 233 3 28 cML_o3 rIL_o3 831 40 49 11667322 500658492 = (11737236, 511151570) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 177 56 55 25 233 3 28 cML_o3 rIL_o3 831 40 9 11737236 511151570 = (11737236, 511151570) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 177 56 55 25 233 3 28 cML_o3 rIL_o3 831 9 0 11737236 511151570 = (11737236, 511151570) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 177 56 55 25 233 3 = (11737236, 511151570) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 56 + 233 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win2.lo win2.hi 1 (win2.ones 3) = true := by
  change rowCheck 1971 2100 1 ⟨130, 177, 56, 55, 25, 3, 1198⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Window 2, o4
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 734, 762, 789, 815, 840, 864, 887, 909, 930, 950, 969, 987, 1004, 1020, 1035, 1049, 1062, 1074, 1085, 1095, 1104, 1112, 1119, 1125, 1130, 1134, 1137]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126]
private theorem hMF_o4 : cFastB 66 65 29 274 65 66 = 1139 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1139 = 33 := by decide +kernel
private theorem hML_o4 : buildCMid 66 65 29 274 (nmin (208 + 1) 65) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1139 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 208 66 65 29 = (200497, 24046284, 8507352) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 153 66 65 29 80 129 0 = 839442 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 153 66 65 29 80 49 839442 = 6670596 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 153 66 65 29 49 0 6670596 = 8930741 := by decide +kernel
private theorem hTR_o4 : triRankFastB 153 208 66 65 29 = 8930741 := by
  apply triRankFastB_of_chunk
  rw [show 208 + 1 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 208 66 65 29 274 4 33 cML_o4 rIL_o4 1139 40 300 0 0 = (1109451, 8884944) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 208 66 65 29 274 4 33 cML_o4 rIL_o4 1139 40 260 1109451 8884944 = (7022822, 86456185) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 208 66 65 29 274 4 33 cML_o4 rIL_o4 1139 40 220 7022822 86456185 = (13407566, 310942138) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 208 66 65 29 274 4 33 cML_o4 rIL_o4 1139 40 180 13407566 310942138 = (18036426, 648648338) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 208 66 65 29 274 4 33 cML_o4 rIL_o4 1139 40 140 18036426 648648338 = (20842886, 962972138) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 208 66 65 29 274 4 33 cML_o4 rIL_o4 1139 40 100 20842886 962972138 = (21891002, 1118992008) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 208 66 65 29 274 4 33 cML_o4 rIL_o4 1139 40 60 21891002 1118992008 = (21957620, 1131073549) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 208 66 65 29 274 4 33 cML_o4 rIL_o4 1139 40 20 21957620 1131073549 = (21957620, 1131073549) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 208 66 65 29 274 4 33 cML_o4 rIL_o4 1139 20 0 21957620 1131073549 = (21957620, 1131073549) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 208 66 65 29 274 4 = (21957620, 1131073549) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 66 + 274 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win2.lo win2.hi 1 (win2.ones 4) = true := by
  change rowCheck 1971 2100 1 ⟨153, 208, 66, 65, 29, 4, 659⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Window 2, o5
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 734, 762, 789, 815, 840, 864, 887, 909, 930, 950, 969, 987, 1004, 1020, 1035, 1049, 1062, 1074, 1085, 1095, 1104, 1112, 1119, 1125, 1130, 1134]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111]
private theorem hMF_o5 : cFastB 66 64 29 274 64 66 = 1137 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1137 = 33 := by decide +kernel
private theorem hML_o5 : buildCMid 66 64 29 274 (nmin (208 + 1) 64) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1137 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 208 66 64 29 = (200209, 24006972, 8488488) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 153 66 64 29 80 129 0 = 836746 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 153 66 64 29 80 49 836746 = 6660589 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 153 66 64 29 49 0 6660589 = 8920734 := by decide +kernel
private theorem hTR_o5 : triRankFastB 153 208 66 64 29 = 8920734 := by
  apply triRankFastB_of_chunk
  rw [show 208 + 1 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 208 66 64 29 274 5 33 cML_o5 rIL_o5 1137 40 300 0 0 = (1103501, 9941006) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 208 66 64 29 274 5 33 cML_o5 rIL_o5 1137 40 260 1103501 9941006 = (6973564, 93414763) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 208 66 64 29 274 5 33 cML_o5 rIL_o5 1137 40 220 6973564 93414763 = (13256972, 326893877) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 208 66 64 29 274 5 33 cML_o5 rIL_o5 1137 40 180 13256972 326893877 = (17773112, 667053197) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 208 66 64 29 274 5 33 cML_o5 rIL_o5 1137 40 140 17773112 667053197 = (20470052, 975401317) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 208 66 64 29 274 5 33 cML_o5 rIL_o5 1137 40 100 20470052 975401317 = (21424007, 1119465068) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 208 66 64 29 274 5 33 cML_o5 rIL_o5 1137 40 60 21424007 1119465068 = (21471387, 1128165616) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 208 66 64 29 274 5 33 cML_o5 rIL_o5 1137 40 20 21471387 1128165616 = (21471387, 1128165616) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 208 66 64 29 274 5 33 cML_o5 rIL_o5 1137 20 0 21471387 1128165616 = (21471387, 1128165616) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 208 66 64 29 274 5 = (21471387, 1128165616) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 66 + 274 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win2.lo win2.hi 1 (win2.ones 5) = true := by
  change rowCheck 1971 2100 1 ⟨153, 208, 66, 64, 29, 5, 934⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Window 2, o6
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 629, 655, 680, 704, 727, 749, 770, 790, 809, 827, 844, 860, 875, 889, 902, 914, 925, 935, 944, 952, 959, 965, 970, 974, 977, 979]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961]
private theorem hMF_o6 : cFastB 61 61 27 251 61 61 = 980 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 980 = 31 := by decide +kernel
private theorem hML_o6 : buildCMid 61 61 27 251 (nmin (190 + 1) 61) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 980 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 190 61 61 27 = (157290, 17259270, 6170388) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 140 61 61 27 80 111 0 = 813136 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 140 61 61 27 80 31 813136 = 5775074 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 140 61 61 27 31 0 5775074 = 6415049 := by decide +kernel
private theorem hTR_o6 : triRankFastB 140 190 61 61 27 = 6415049 := by
  apply triRankFastB_of_chunk
  rw [show 190 + 1 = 80 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 111 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 190 61 61 27 251 6 31 cML_o6 rIL_o6 980 40 272 0 0 = (990451, 9917066) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 190 61 61 27 251 6 31 cML_o6 rIL_o6 980 40 232 990451 9917066 = (5813492, 88961680) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 190 61 61 27 251 6 31 cML_o6 rIL_o6 980 40 192 5813492 88961680 = (10352903, 287043706) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 190 61 61 27 251 6 31 cML_o6 rIL_o6 980 40 152 10352903 287043706 = (13337663, 533464746) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 190 61 61 27 251 6 31 cML_o6 rIL_o6 980 40 112 13337663 533464746 = (14758189, 704818702) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 190 61 61 27 251 6 31 cML_o6 rIL_o6 980 40 72 14758189 704818702 = (14967478, 737034790) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 190 61 61 27 251 6 31 cML_o6 rIL_o6 980 40 32 14967478 737034790 = (14967478, 737034790) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 190 61 61 27 251 6 31 cML_o6 rIL_o6 980 32 0 14967478 737034790 = (14967478, 737034790) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 190 61 61 27 251 6 = (14967478, 737034790) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 61 + 251 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win2.lo win2.hi 1 (win2.ones 6) = true := by
  change rowCheck 1971 2100 1 ⟨140, 190, 61, 61, 27, 6, 13452⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Window 2, o7
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 695, 722, 748, 773, 797, 820, 842, 863, 883, 902, 920, 937, 953, 968, 982, 995, 1007, 1018, 1028, 1037, 1045, 1052, 1058, 1063, 1067, 1070]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038]
private theorem hMF_o7 : cFastB 64 63 28 264 63 64 = 1072 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1072 = 32 := by decide +kernel
private theorem hML_o7 : buildCMid 64 63 28 264 (nmin (200 + 1) 63) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1072 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 200 64 63 28 = (181200, 20918292, 7449162) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 147 64 63 28 80 121 0 = 827586 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 147 64 63 28 80 41 827586 = 6335186 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 147 64 63 28 41 0 6335186 = 7736979 := by decide +kernel
private theorem hTR_o7 : triRankFastB 147 200 64 63 28 = 7736979 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 200 64 63 28 264 7 32 cML_o7 rIL_o7 1072 40 288 0 0 = (1044001, 11495118) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 200 64 63 28 264 7 32 cML_o7 rIL_o7 1072 40 248 1044001 11495118 = (6402407, 101645920) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 200 64 63 28 264 7 32 cML_o7 rIL_o7 1072 40 208 6402407 101645920 = (11780524, 331258316) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 200 64 63 28 264 7 32 cML_o7 rIL_o7 1072 40 168 11780524 331258316 = (15464404, 631721316) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 200 64 63 28 264 7 32 cML_o7 rIL_o7 1072 40 128 15464404 631721316 = (17433234, 868388075) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 200 64 63 28 264 7 32 cML_o7 rIL_o7 1072 40 88 17433234 868388075 = (17890274, 939380053) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 200 64 63 28 264 7 32 cML_o7 rIL_o7 1072 40 48 17890274 939380053 = (17891440, 939602864) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 200 64 63 28 264 7 32 cML_o7 rIL_o7 1072 40 8 17891440 939602864 = (17891440, 939602864) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 200 64 63 28 264 7 32 cML_o7 rIL_o7 1072 8 0 17891440 939602864 = (17891440, 939602864) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 200 64 63 28 264 7 = (17891440, 939602864) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 64 + 264 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win2.lo win2.hi 1 (win2.ones 7) = true := by
  change rowCheck 1971 2100 1 ⟨147, 200, 64, 63, 28, 7, 12370⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Window 2, o8
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 910, 945, 979, 1012, 1044, 1075, 1105, 1134, 1162, 1189, 1215, 1240, 1264, 1287, 1309, 1330, 1350, 1369, 1387, 1404, 1420, 1435, 1449, 1462, 1474, 1485, 1495, 1504, 1512, 1519, 1525, 1530, 1534, 1537]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956, 991, 1026, 1062, 1098, 1135, 1172, 1210, 1248, 1287, 1326, 1366, 1406, 1447, 1488, 1530]
private theorem hMF_o8 : cFastB 77 76 34 316 76 77 = 1539 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1539 = 39 := by decide +kernel
private theorem hML_o8 : buildCMid 77 76 34 316 (nmin (239 + 1) 76) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 12 1539 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 239 77 76 34 = (310147, 42827056, 15365539) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 176 77 76 34 80 160 0 = 1001592 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 176 77 76 34 80 80 1001592 = 8163318 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 176 77 76 34 80 0 8163318 = 15859174 := by decide +kernel
private theorem hTR_o8 : triRankFastB 176 239 77 76 34 = 15859174 := by
  apply triRankFastB_of_chunk
  rw [show 239 + 1 = 80 + 160 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 160 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 239 77 76 34 316 12 39 cML_o8 rIL_o8 1539 40 353 0 0 = (1246301, 19946449) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 239 77 76 34 316 12 39 cML_o8 rIL_o8 1539 40 313 1246301 19946449 = (8576008, 167448131) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 239 77 76 34 316 12 39 cML_o8 rIL_o8 1539 40 273 8576008 167448131 = (18546109, 557904341) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 239 77 76 34 316 12 39 cML_o8 rIL_o8 1539 40 233 18546109 557904341 = (26149880, 1143959178) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 239 77 76 34 316 12 39 cML_o8 rIL_o8 1539 40 193 26149880 1143959178 = (31291260, 1743584258) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 239 77 76 34 316 12 39 cML_o8 rIL_o8 1539 40 153 31291260 1743584258 = (33972025, 2160098260) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 239 77 76 34 316 12 39 cML_o8 rIL_o8 1539 40 113 33972025 2160098260 = (34568045, 2274148489) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 239 77 76 34 316 12 39 cML_o8 rIL_o8 1539 40 73 34568045 2274148489 = (34569680, 2274523069) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 239 77 76 34 316 12 39 cML_o8 rIL_o8 1539 40 33 34569680 2274523069 = (34569680, 2274523069) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 239 77 76 34 316 12 39 cML_o8 rIL_o8 1539 33 0 34569680 2274523069 = (34569680, 2274523069) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 239 77 76 34 316 12 = (34569680, 2274523069) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 77 + 316 = 40 + 353 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 353 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win2.lo win2.hi 1 (win2.ones 8) = true := by
  change rowCheck 1971 2100 1 ⟨176, 239, 77, 76, 34, 12, 13637⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Window 2, h0
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem hMF_h0 : cFastB 19 18 8 82 18 19 = 107 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 107 = 10 := by decide +kernel
private theorem hML_h0 : buildCMid 19 18 8 82 (nmin (63 + 1) 18) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 107 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 63 19 18 8 = (5841, 210519, 70059) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 46 19 18 8 64 0 0 = 79350 := by decide +kernel
private theorem hTR_h0 : triRankFastB 46 63 19 18 8 = 79350 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 63 19 18 8 82 1 10 cML_h0 rIL_h0 107 40 61 0 0 = (135418, 1179341) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 63 19 18 8 82 1 10 cML_h0 rIL_h0 107 40 21 135418 1179341 = (195939, 3157677) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 63 19 18 8 82 1 10 cML_h0 rIL_h0 107 21 0 195939 3157677 = (195939, 3157677) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 63 19 18 8 82 1 = (195939, 3157677) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 19 + 82 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win2.lo win2.hi 2 (win2.h0) = true := by
  change rowCheck 1971 2100 2 ⟨46, 63, 19, 18, 8, 1, 85⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Window 2, h1
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814, 852, 891, 930]
private theorem hMF_h1 : cFastB 60 60 27 246 60 60 = 952 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_h1 : buildCMid 60 60 27 246 (nmin (186 + 1) 60) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 20 952 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 186 60 60 27 = (149464, 16065238, 5774258) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 137 60 60 27 80 107 0 = 809347 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 137 60 60 27 80 27 809347 = 5528436 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 137 60 60 27 27 0 5528436 = 5957781 := by decide +kernel
private theorem hTR_h1 : triRankFastB 137 186 60 60 27 = 5957781 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 186 60 60 27 246 20 30 cML_h1 rIL_h1 952 40 266 0 0 = (883351, 21215878) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 186 60 60 27 246 20 30 cML_h1 rIL_h1 952 40 226 883351 21215878 = (4988885, 153564142) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 186 60 60 27 246 20 30 cML_h1 rIL_h1 952 40 186 4988885 153564142 = (8436245, 379104822) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 186 60 60 27 246 20 30 cML_h1 rIL_h1 952 40 146 8436245 379104822 = (10360405, 580363902) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 186 60 60 27 246 20 30 cML_h1 rIL_h1 952 40 106 10360405 580363902 = (10843521, 648219324) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 186 60 60 27 246 20 30 cML_h1 rIL_h1 952 40 66 10843521 648219324 = (10844130, 648328076) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 186 60 60 27 246 20 30 cML_h1 rIL_h1 952 40 26 10844130 648328076 = (10844130, 648328076) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 186 60 60 27 246 20 30 cML_h1 rIL_h1 952 26 0 10844130 648328076 = (10844130, 648328076) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 186 60 60 27 246 20 = (10844130, 648328076) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 60 + 246 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win2.lo win2.hi 2 (win2.h1) = true := by
  change rowCheck 1971 2100 2 ⟨137, 186, 60, 60, 27, 20, 167⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win2_ok : windowCheck win2 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
