import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

def win4 : WindowCert :=
  { lo := 2401, hi := 2750
    ones := ![
    ⟨98, 133, 42, 41, 18, 0, 61171⟩,
    ⟨108, 147, 46, 46, 20, 1, 618119⟩,
    ⟨121, 164, 52, 51, 23, 2, 4875⟩,
    ⟨134, 182, 58, 57, 26, 3, 2379⟩,
    ⟨158, 215, 69, 68, 32, 4, 1036⟩,
    ⟨149, 203, 65, 65, 28, 5, 5746⟩,
    ⟨155, 211, 67, 66, 30, 6, 16328⟩,
    ⟨164, 223, 71, 70, 31, 7, 21252⟩,
    ⟨205, 279, 89, 89, 38, 12, 45860⟩
    ]
    h0 := ⟨41, 56, 17, 16, 7, 1, 80⟩
    h1 := ⟨127, 173, 55, 55, 24, 17, 161⟩ }

-- Window 4, o0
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
private theorem row_o0_ok : rowCheck win4.lo win4.hi 1 (win4.ones 0) = true := by
  change rowCheck 2401 2750 1 ⟨98, 133, 42, 41, 18, 0, 61171⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Window 4, o1
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549]
private theorem hMF_o1 : cFastB 46 46 20 193 46 46 = 567 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 567 = 23 := by decide +kernel
private theorem hML_o1 : buildCMid 46 46 20 193 (nmin (147 + 1) 46) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 567 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 147 46 46 20 = (70875, 5996781, 2091187) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 108 46 46 20 80 68 0 = 600621 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 108 46 46 20 68 0 600621 = 2235699 := by decide +kernel
private theorem hTR_o1 : triRankFastB 108 147 46 46 20 = 2235699 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 147 46 46 20 193 1 23 cML_o1 rIL_o1 567 40 199 0 0 = (764351, 3840429) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 147 46 46 20 193 1 23 cML_o1 rIL_o1 567 40 159 764351 3840429 = (3206575, 40472961) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 147 46 46 20 193 1 23 cML_o1 rIL_o1 567 40 119 3206575 40472961 = (4907318, 122228603) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 147 46 46 20 193 1 23 cML_o1 rIL_o1 567 40 79 4907318 122228603 = (5702498, 190510621) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 147 46 46 20 193 1 23 cML_o1 rIL_o1 567 40 39 5702498 190510621 = (5799588, 201918225) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 147 46 46 20 193 1 23 cML_o1 rIL_o1 567 39 0 5799588 201918225 = (5799588, 201918225) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 147 46 46 20 193 1 = (5799588, 201918225) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 46 + 193 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win4.lo win4.hi 1 (win4.ones 1) = true := by
  change rowCheck 2401 2750 1 ⟨108, 147, 46, 46, 20, 1, 618119⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Window 4, o2
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 467, 489, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714, 717]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693]
private theorem hMF_o2 : cFastB 52 51 23 216 51 52 = 719 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 719 = 26 := by decide +kernel
private theorem hML_o2 : buildCMid 52 51 23 216 (nmin (164 + 1) 51) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 719 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 164 52 51 23 = (99967, 9451176, 3338984) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 121 52 51 23 80 85 0 = 695004 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 121 52 51 23 80 5 695004 = 3538300 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 121 52 51 23 5 0 3538300 = 3542430 := by decide +kernel
private theorem hTR_o2 : triRankFastB 121 164 52 51 23 = 3542430 := by
  apply triRankFastB_of_chunk
  rw [show 164 + 1 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 164 52 51 23 216 2 26 cML_o2 rIL_o2 719 40 228 0 0 = (859551, 5173404) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 164 52 51 23 216 2 26 cML_o2 rIL_o2 719 40 188 859551 5173404 = (4239482, 52724700) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 164 52 51 23 216 2 26 cML_o2 rIL_o2 719 40 148 4239482 52724700 = (6922082, 171369589) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 164 52 51 23 216 2 26 cML_o2 rIL_o2 719 40 108 6922082 171369589 = (8457302, 298623029) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 164 52 51 23 216 2 26 cML_o2 rIL_o2 719 40 68 8457302 298623029 = (8906398, 351735593) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 164 52 51 23 216 2 26 cML_o2 rIL_o2 719 40 28 8906398 351735593 = (8911988, 352576194) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 164 52 51 23 216 2 26 cML_o2 rIL_o2 719 28 0 8911988 352576194 = (8911988, 352576194) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 164 52 51 23 216 2 = (8911988, 352576194) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 52 + 216 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win4.lo win4.hi 1 (win4.ones 2) = true := by
  change rowCheck 2401 2750 1 ⟨121, 164, 52, 51, 23, 2, 4875⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Window 4, o3
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882]
private theorem hMF_o3 : cFastB 58 57 26 240 57 58 = 890 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 890 = 29 := by decide +kernel
private theorem hML_o3 : buildCMid 58 57 26 240 (nmin (182 + 1) 57) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 890 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 182 58 57 26 = (137089, 14393658, 5116396) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 134 58 57 26 80 103 0 = 764816 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 134 58 57 26 80 23 764816 = 5085124 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 134 58 57 26 23 0 5085124 = 5355374 := by decide +kernel
private theorem hTR_o3 : triRankFastB 134 182 58 57 26 = 5355374 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 182 58 57 26 240 3 29 cML_o3 rIL_o3 890 40 258 0 0 = (960701, 6738268) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 182 58 57 26 240 3 29 cML_o3 rIL_o3 890 40 218 960701 6738268 = (5386313, 66770247) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 182 58 57 26 240 3 29 cML_o3 rIL_o3 890 40 178 5386313 66770247 = (9390037, 228488295) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 182 58 57 26 240 3 29 cML_o3 rIL_o3 890 40 138 9390037 228488295 = (11984597, 433745355) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 182 58 57 26 240 3 29 cML_o3 rIL_o3 890 40 98 11984597 433745355 = (13163436, 571421061) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 182 58 57 26 240 3 29 cML_o3 rIL_o3 890 40 58 13163436 571421061 = (13309580, 593230555) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 182 58 57 26 240 3 29 cML_o3 rIL_o3 890 40 18 13309580 593230555 = (13309580, 593230555) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 182 58 57 26 240 3 29 cML_o3 rIL_o3 890 18 0 13309580 593230555 = (13309580, 593230555) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 182 58 57 26 240 3 = (13309580, 593230555) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 58 + 240 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win4.lo win4.hi 1 (win4.ones 3) = true := by
  change rowCheck 2401 2750 1 ⟨134, 182, 58, 57, 26, 3, 2379⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Window 4, o4
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230]
private theorem hMF_o4 : cFastB 69 68 32 284 68 69 = 1253 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1253 = 35 := by decide +kernel
private theorem hML_o4 : buildCMid 69 68 32 284 (nmin (215 + 1) 68) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1253 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 215 69 68 32 = (227454, 28240106, 10133122) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 158 69 68 32 80 136 0 = 897006 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 158 69 68 32 80 56 897006 = 7194197 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 158 69 68 32 56 0 7194197 = 10424820 := by decide +kernel
private theorem hTR_o4 : triRankFastB 158 215 69 68 32 = 10424820 := by
  apply triRankFastB_of_chunk
  rw [show 215 + 1 = 80 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 136 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 215 69 68 32 284 4 35 cML_o4 rIL_o4 1253 40 313 0 0 = (1151101, 9217017) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 215 69 68 32 284 4 35 cML_o4 rIL_o4 1253 40 273 1151101 9217017 = (7553609, 90194515) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 215 69 68 32 284 4 35 cML_o4 rIL_o4 1253 40 233 7553609 90194515 = (14995747, 331658936) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 215 69 68 32 284 4 35 cML_o4 rIL_o4 1253 40 193 14995747 331658936 = (20545466, 716846886) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 215 69 68 32 284 4 35 cML_o4 rIL_o4 1253 40 153 20545466 716846886 = (24090486, 1101892106) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 215 69 68 32 284 4 35 cML_o4 rIL_o4 1253 40 113 24090486 1101892106 = (25659961, 1331337465) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 215 69 68 32 284 4 35 cML_o4 rIL_o4 1253 40 73 25659961 1331337465 = (25860544, 1367322380) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 215 69 68 32 284 4 35 cML_o4 rIL_o4 1253 40 33 25860544 1367322380 = (25860544, 1367322380) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 215 69 68 32 284 4 35 cML_o4 rIL_o4 1253 33 0 25860544 1367322380 = (25860544, 1367322380) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 215 69 68 32 284 4 = (25860544, 1367322380) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 69 + 284 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win4.lo win4.hi 1 (win4.ones 4) = true := by
  change rowCheck 2401 2750 1 ⟨158, 215, 69, 68, 32, 4, 1036⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Window 4, o5
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 696, 724, 751, 777, 802, 826, 849, 871, 892, 912, 931, 949, 966, 982, 997, 1011, 1024, 1036, 1047, 1057, 1066, 1074, 1081, 1087, 1092, 1096, 1099, 1101]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077]
private theorem hMF_o5 : cFastB 65 65 28 268 65 65 = 1102 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1102 = 33 := by decide +kernel
private theorem hML_o5 : buildCMid 65 65 28 268 (nmin (203 + 1) 65) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1102 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 203 65 65 28 = (188993, 22149098, 7882229) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 149 65 65 28 80 124 0 = 831750 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 149 65 65 28 80 44 831750 = 6469926 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 149 65 65 28 44 0 6469926 = 8161725 := by decide +kernel
private theorem hTR_o5 : triRankFastB 149 203 65 65 28 = 8161725 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 203 65 65 28 268 5 33 cML_o5 rIL_o5 1102 40 293 0 0 = (1073751, 9674061) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 203 65 65 28 268 5 33 cML_o5 rIL_o5 1102 40 253 1073751 9674061 = (6682600, 90556026) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 203 65 65 28 268 5 33 cML_o5 rIL_o5 1102 40 213 6682600 90556026 = (12529187, 313012037) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 203 65 65 28 268 5 33 cML_o5 rIL_o5 1102 40 173 12529187 313012037 = (16656587, 628087857) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 203 65 65 28 268 5 33 cML_o5 rIL_o5 1102 40 133 16656587 628087857 = (19020788, 900439015) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 203 65 65 28 268 5 33 cML_o5 rIL_o5 1102 40 93 19020788 900439015 = (19742453, 1009631070) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 203 65 65 28 268 5 33 cML_o5 rIL_o5 1102 40 53 19742453 1009631070 = (19759512, 1012777025) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 203 65 65 28 268 5 33 cML_o5 rIL_o5 1102 40 13 19759512 1012777025 = (19759512, 1012777025) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 203 65 65 28 268 5 33 cML_o5 rIL_o5 1102 13 0 19759512 1012777025 = (19759512, 1012777025) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 203 65 65 28 268 5 = (19759512, 1012777025) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 65 + 268 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win4.lo win4.hi 1 (win4.ones 5) = true := by
  change rowCheck 2401 2750 1 ⟨149, 203, 65, 65, 28, 5, 5746⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Window 4, o6
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 743, 772, 800, 827, 853, 878, 902, 925, 947, 968, 988, 1007, 1025, 1042, 1058, 1073, 1087, 1100, 1112, 1123, 1133, 1142, 1150, 1157, 1163, 1168, 1172, 1175]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162]
private theorem hMF_o6 : cFastB 67 66 30 278 66 67 = 1177 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1177 = 34 := by decide +kernel
private theorem hML_o6 : buildCMid 67 66 30 278 (nmin (211 + 1) 66) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1177 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 211 67 66 30 = (210128, 25567772, 9067271) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 155 67 66 30 80 132 0 = 847927 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 155 67 66 30 80 52 847927 = 6819710 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 155 67 66 30 52 0 6819710 = 9462478 := by decide +kernel
private theorem hTR_o6 : triRankFastB 155 211 67 66 30 = 9462478 := by
  apply triRankFastB_of_chunk
  rw [show 211 + 1 = 80 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 132 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 211 67 66 30 278 6 34 cML_o6 rIL_o6 1177 40 305 0 0 = (1115401, 11163185) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 211 67 66 30 278 6 34 cML_o6 rIL_o6 1177 40 265 1115401 11163185 = (7143201, 102174055) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 211 67 66 30 278 6 34 cML_o6 rIL_o6 1177 40 225 7143201 102174055 = (13724292, 352276940) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 211 67 66 30 278 6 34 cML_o6 rIL_o6 1177 40 185 13724292 352276940 = (18474352, 714387480) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 211 67 66 30 278 6 34 cML_o6 rIL_o6 1177 40 145 18474352 714387480 = (21341212, 1044970020) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 211 67 66 30 278 6 34 cML_o6 rIL_o6 1177 40 105 21341212 1044970020 = (22391256, 1204803765) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 211 67 66 30 278 6 34 cML_o6 rIL_o6 1177 40 65 22391256 1204803765 = (22452196, 1216074753) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 211 67 66 30 278 6 34 cML_o6 rIL_o6 1177 40 25 22452196 1216074753 = (22452196, 1216074753) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 211 67 66 30 278 6 34 cML_o6 rIL_o6 1177 25 0 22452196 1216074753 = (22452196, 1216074753) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 211 67 66 30 278 6 = (22452196, 1216074753) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 67 + 278 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win4.lo win4.hi 1 (win4.ones 6) = true := by
  change rowCheck 2401 2750 1 ⟨155, 211, 67, 66, 30, 6, 16328⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Window 4, o7
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 752, 784, 816, 847, 877, 906, 934, 961, 987, 1012, 1036, 1059, 1081, 1102, 1122, 1141, 1159, 1176, 1192, 1207, 1221, 1234, 1246, 1257, 1267, 1276, 1284, 1291, 1297, 1302, 1306, 1309]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285]
private theorem hMF_o7 : cFastB 71 70 31 294 70 71 = 1311 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1311 = 36 := by decide +kernel
private theorem hML_o7 : buildCMid 71 70 31 294 (nmin (223 + 1) 70) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1311 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 223 71 70 31 = (247159, 31794821, 11278065) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 164 71 70 31 80 144 0 = 897682 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 164 71 70 31 80 64 897682 = 7338676 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 164 71 70 31 64 0 7338676 = 11785446 := by decide +kernel
private theorem hTR_o7 : triRankFastB 164 223 71 70 31 = 11785446 := by
  apply triRankFastB_of_chunk
  rw [show 223 + 1 = 80 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 144 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 223 71 70 31 294 7 36 cML_o7 rIL_o7 1311 40 325 0 0 = (1180851, 12996765) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 223 71 70 31 294 7 36 cML_o7 rIL_o7 1311 40 285 1180851 12996765 = (7849787, 117089447) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 223 71 70 31 294 7 36 cML_o7 rIL_o7 1311 40 245 7849787 117089447 = (15796511, 406545402) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 223 71 70 31 294 7 36 cML_o7 rIL_o7 1311 40 205 15796511 406545402 = (21732569, 846479480) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 223 71 70 31 294 7 36 cML_o7 rIL_o7 1311 40 165 21732569 846479480 = (25571029, 1281939760) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 223 71 70 31 294 7 36 cML_o7 rIL_o7 1311 40 125 25571029 1281939760 = (27329565, 1548160381) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 223 71 70 31 294 7 36 cML_o7 rIL_o7 1311 40 85 27329565 1548160381 = (27578964, 1594365892) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 223 71 70 31 294 7 36 cML_o7 rIL_o7 1311 40 45 27578964 1594365892 = (27578964, 1594365892) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 223 71 70 31 294 7 36 cML_o7 rIL_o7 1311 40 5 27578964 1594365892 = (27578964, 1594365892) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 223 71 70 31 294 7 36 cML_o7 rIL_o7 1311 5 0 27578964 1594365892 = (27578964, 1594365892) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 223 71 70 31 294 7 = (27578964, 1594365892) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 71 + 294 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 325 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win4.lo win4.hi 1 (win4.ones 7) = true := by
  change rowCheck 2401 2750 1 ⟨164, 223, 71, 70, 31, 7, 21252⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Window 4, o8
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1092, 1131, 1170, 1209, 1248, 1287, 1325, 1362, 1398, 1433, 1467, 1500, 1532, 1563, 1593, 1622, 1650, 1677, 1703, 1728, 1752, 1775, 1797, 1818, 1838, 1857, 1875, 1892, 1908, 1923, 1937, 1950, 1962, 1973, 1983, 1992, 2000, 2007, 2013, 2018, 2022, 2025, 2027]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956, 991, 1026, 1062, 1098, 1135, 1172, 1210, 1248, 1287, 1326, 1366, 1406, 1447, 1488, 1530, 1572, 1615, 1658, 1702, 1746, 1791, 1836, 1882, 1928, 1975, 2022]
private theorem hMF_o8 : cFastB 89 89 38 368 89 89 = 2028 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2028 = 45 := by decide +kernel
private theorem hML_o8 : buildCMid 89 89 38 368 (nmin (279 + 1) 89) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 12 2028 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 279 89 89 38 = (477594, 76893986, 27286792) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 205 89 89 38 80 200 0 = 1085506 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 205 89 89 38 80 120 1085506 = 9159799 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 205 89 89 38 80 40 9159799 = 26370509 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 205 89 89 38 40 0 26370509 = 28387953 := by decide +kernel
private theorem hTR_o8 : triRankFastB 205 279 89 89 38 = 28387953 := by
  apply triRankFastB_of_chunk
  rw [show 279 + 1 = 80 + 200 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 200 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 279 89 89 38 368 12 45 cML_o8 rIL_o8 2028 40 417 0 0 = (1484301, 23748009) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 279 89 89 38 368 12 45 cML_o8 rIL_o8 2028 40 377 1484301 23748009 = (10423569, 202349896) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 279 89 89 38 368 12 45 cML_o8 rIL_o8 2028 40 337 10423569 202349896 = (26661757, 712832660) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 279 89 89 38 368 12 45 cML_o8 rIL_o8 2028 40 297 26661757 712832660 = (40462549, 1606291010) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 279 89 89 38 368 12 45 cML_o8 rIL_o8 2028 40 257 40462549 1606291010 = (51035109, 2708652530) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 279 89 89 38 368 12 45 cML_o8 rIL_o8 2028 40 217 51035109 2708652530 = (58362869, 3762876450) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 279 89 89 38 368 12 45 cML_o8 rIL_o8 2028 40 177 58362869 3762876450 = (62447614, 4509738507) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 279 89 89 38 368 12 45 cML_o8 rIL_o8 2028 40 137 62447614 4509738507 = (63665214, 4777793227) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 279 89 89 38 368 12 45 cML_o8 rIL_o8 2028 40 97 63665214 4777793227 = (63703140, 4787492771) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 279 89 89 38 368 12 45 cML_o8 rIL_o8 2028 40 57 63703140 4787492771 = (63703140, 4787492771) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 279 89 89 38 368 12 45 cML_o8 rIL_o8 2028 40 17 63703140 4787492771 = (63703140, 4787492771) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 279 89 89 38 368 12 45 cML_o8 rIL_o8 2028 17 0 63703140 4787492771 = (63703140, 4787492771) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 279 89 89 38 368 12 = (63703140, 4787492771) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 89 + 368 = 40 + 417 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 417 = 40 + 377 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 377 = 40 + 337 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 337 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win4.lo win4.hi 1 (win4.ones 8) = true := by
  change rowCheck 2401 2750 1 ⟨205, 279, 89, 89, 38, 12, 45860⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Window 4, h0
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem hMF_h0 : cFastB 17 16 7 73 16 17 = 87 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 87 = 9 := by decide +kernel
private theorem hML_h0 : buildCMid 17 16 7 73 (nmin (56 + 1) 16) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 87 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 56 17 16 7 = (4228, 135512, 45120) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 41 17 16 7 57 0 0 = 51465 := by decide +kernel
private theorem hTR_h0 : triRankFastB 41 56 17 16 7 = 51465 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 56 17 16 7 73 1 9 cML_h0 rIL_h0 87 40 50 0 0 = (97212, 912567) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 56 17 16 7 73 1 9 cML_h0 rIL_h0 87 40 10 97212 912567 = (125156, 1814228) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 56 17 16 7 73 1 9 cML_h0 rIL_h0 87 10 0 125156 1814228 = (125156, 1814228) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 56 17 16 7 73 1 = (125156, 1814228) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 17 + 73 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win4.lo win4.hi 2 (win4.h0) = true := by
  change rowCheck 2401 2750 2 ⟨41, 56, 17, 16, 7, 1, 80⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Window 4, h1
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 524, 547, 569, 590, 610, 629, 647, 664, 680, 695, 709, 722, 734, 745, 755, 764, 772, 779, 785, 790, 794, 797, 799]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731, 766]
private theorem hMF_h1 : cFastB 55 55 24 228 55 55 = 800 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 800 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 55 55 24 228 (nmin (173 + 1) 55) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 17 800 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 173 55 55 24 = (117200, 11694400, 4138700) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 127 55 55 24 80 94 0 = 714755 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 127 55 55 24 80 14 714755 = 4259281 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 127 55 55 24 14 0 4259281 = 4324941 := by decide +kernel
private theorem hTR_h1 : triRankFastB 127 173 55 55 24 = 4324941 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 173 55 55 24 228 17 28 cML_h1 rIL_h1 800 40 243 0 0 = (823851, 17317935) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 173 55 55 24 228 17 28 cML_h1 rIL_h1 800 40 203 823851 17317935 = (4194811, 122479322) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 173 55 55 24 228 17 28 cML_h1 rIL_h1 800 40 163 4194811 122479322 = (6714091, 289955362) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 173 55 55 24 228 17 28 cML_h1 rIL_h1 800 40 123 6714091 289955362 = (7953387, 420255058) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 173 55 55 24 228 17 28 cML_h1 rIL_h1 800 40 83 7953387 420255058 = (8123326, 443827923) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 173 55 55 24 228 17 28 cML_h1 rIL_h1 800 40 43 8123326 443827923 = (8123326, 443827923) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 173 55 55 24 228 17 28 cML_h1 rIL_h1 800 40 3 8123326 443827923 = (8123326, 443827923) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 173 55 55 24 228 17 28 cML_h1 rIL_h1 800 3 0 8123326 443827923 = (8123326, 443827923) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 173 55 55 24 228 17 = (8123326, 443827923) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 55 + 228 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win4.lo win4.hi 2 (win4.h1) = true := by
  change rowCheck 2401 2750 2 ⟨127, 173, 55, 55, 24, 17, 161⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win4_ok : windowCheck win4 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
