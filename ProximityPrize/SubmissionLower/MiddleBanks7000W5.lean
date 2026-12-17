import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

def win5 : WindowCert :=
  { lo := 2751, hi := 2950
    ones := ![
    ⟨98, 133, 42, 41, 18, 0, 69110⟩,
    ⟨108, 147, 47, 46, 21, 1, 50045⟩,
    ⟨121, 164, 52, 50, 23, 2, 64440⟩,
    ⟨132, 179, 57, 55, 25, 3, 15807⟩,
    ⟨143, 194, 61, 59, 26, 4, 391971⟩,
    ⟨152, 207, 65, 64, 28, 5, 20323⟩,
    ⟨158, 215, 69, 69, 30, 6, 570497⟩,
    ⟨169, 230, 73, 71, 32, 7, 107036⟩,
    ⟨227, 309, 97, 97, 38, 12, 42906⟩
    ]
    h0 := ⟨35, 48, 14, 14, 6, 1, 88⟩
    h1 := ⟨128, 174, 56, 55, 25, 18, 170⟩ }

-- Window 5, o0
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
private theorem row_o0_ok : rowCheck win5.lo win5.hi 1 (win5.ones 0) = true := by
  change rowCheck 2751 2950 1 ⟨98, 133, 42, 41, 18, 0, 69110⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Window 5, o1
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573]
private theorem hMF_o1 : cFastB 47 46 21 194 46 47 = 593 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 593 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 47 46 21 194 (nmin (147 + 1) 46) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 593 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 147 47 46 21 = (73852, 6264724, 2229221) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 108 47 46 21 80 68 0 = 633744 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 108 47 46 21 68 0 633744 = 2321382 := by decide +kernel
private theorem hTR_o1 : triRankFastB 108 147 47 46 21 = 2321382 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 147 47 46 21 194 1 24 cML_o1 rIL_o1 593 40 201 0 0 = (764351, 3840429) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 147 47 46 21 194 1 24 cML_o1 rIL_o1 593 40 161 764351 3840429 = (3305861, 40690814) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 147 47 46 21 194 1 24 cML_o1 rIL_o1 593 40 121 3305861 40690814 = (5101335, 124913022) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 147 47 46 21 194 1 24 cML_o1 rIL_o1 593 40 81 5101335 124913022 = (5949835, 196812220) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 147 47 46 21 194 1 24 cML_o1 rIL_o1 593 40 41 5949835 196812220 = (6059635, 209606208) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 147 47 46 21 194 1 24 cML_o1 rIL_o1 593 40 1 6059635 209606208 = (6059635, 209606208) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 147 47 46 21 194 1 24 cML_o1 rIL_o1 593 1 0 6059635 209606208 = (6059635, 209606208) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 147 47 46 21 194 1 = (6059635, 209606208) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 47 + 194 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win5.lo win5.hi 1 (win5.ones 1) = true := by
  change rowCheck 2751 2950 1 ⟨108, 147, 47, 46, 21, 1, 50045⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Window 5, o2
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 467, 489, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693]
private theorem hMF_o2 : cFastB 52 50 23 216 50 52 = 717 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 717 = 26 := by decide +kernel
private theorem hML_o2 : buildCMid 52 50 23 216 (nmin (164 + 1) 50) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 717 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 164 52 50 23 = (99739, 9426666, 3327242) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 121 52 50 23 80 85 0 = 692325 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 121 52 50 23 80 5 692325 = 3531983 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 121 52 50 23 5 0 3531983 = 3536113 := by decide +kernel
private theorem hTR_o2 : triRankFastB 121 164 52 50 23 = 3536113 := by
  apply triRankFastB_of_chunk
  rw [show 164 + 1 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 164 52 50 23 216 2 26 cML_o2 rIL_o2 717 40 228 0 0 = (859551, 5173404) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 164 52 50 23 216 2 26 cML_o2 rIL_o2 717 40 188 859551 5173404 = (4232984, 52716354) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 164 52 50 23 216 2 26 cML_o2 rIL_o2 717 40 148 4232984 52716354 = (6907016, 171244768) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 164 52 50 23 216 2 26 cML_o2 rIL_o2 717 40 108 6907016 171244768 = (8436596, 298191288) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 164 52 50 23 216 2 26 cML_o2 rIL_o2 717 40 68 8436596 298191288 = (8883252, 351050997) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 164 52 50 23 216 2 26 cML_o2 rIL_o2 717 40 28 8883252 351050997 = (8888732, 351875476) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 164 52 50 23 216 2 26 cML_o2 rIL_o2 717 28 0 8888732 351875476 = (8888732, 351875476) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 164 52 50 23 216 2 = (8888732, 351875476) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 52 + 216 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win5.lo win5.hi 1 (win5.ones 2) = true := by
  change rowCheck 2751 2950 1 ⟨121, 164, 52, 50, 23, 2, 64440⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Window 5, o3
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 558, 582, 605, 627, 648, 668, 687, 705, 722, 738, 753, 767, 780, 792, 803, 813, 822, 830, 837, 843, 848, 852]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852]
private theorem hMF_o3 : cFastB 57 55 25 236 55 57 = 855 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 855 = 29 := by decide +kernel
private theorem hML_o3 : buildCMid 57 55 25 236 (nmin (179 + 1) 55) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 855 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 179 57 55 25 = (129616, 13379470, 4739252) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 132 57 55 25 80 100 0 = 752577 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 132 57 55 25 80 20 752577 = 4820870 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 132 57 55 25 20 0 4820870 = 5002205 := by decide +kernel
private theorem hTR_o3 : triRankFastB 132 179 57 55 25 = 5002205 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 179 57 55 25 236 3 29 cML_o3 rIL_o3 855 40 253 0 0 = (942851, 6613801) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 179 57 55 25 236 3 29 cML_o3 rIL_o3 855 40 213 942851 6613801 = (5165747, 65248869) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 179 57 55 25 236 3 29 cML_o3 rIL_o3 855 40 173 5165747 65248869 = (8886755, 219872522) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 179 57 55 25 236 3 29 cML_o3 rIL_o3 855 40 133 8886755 219872522 = (11250295, 409784942) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 179 57 55 25 236 3 29 cML_o3 rIL_o3 855 40 93 11250295 409784942 = (12259256, 528557488) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 179 57 55 25 236 3 29 cML_o3 rIL_o3 855 40 53 12259256 528557488 = (12355429, 542954044) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 179 57 55 25 236 3 29 cML_o3 rIL_o3 855 40 13 12355429 542954044 = (12355429, 542954044) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 179 57 55 25 236 3 29 cML_o3 rIL_o3 855 13 0 12355429 542954044 = (12355429, 542954044) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 179 57 55 25 236 3 = (12355429, 542954044) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 57 + 236 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win5.lo win5.hi 1 (win5.ones 3) = true := by
  change rowCheck 2751 2950 1 ⟨132, 179, 57, 55, 25, 3, 15807⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Window 5, o4
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 647, 672, 696, 719, 741, 762, 782, 801, 819, 836, 852, 867, 881, 894, 906, 917, 927, 936, 944, 951, 957, 962, 966]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962]
private theorem hMF_o4 : cFastB 61 59 26 255 59 61 = 969 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 969 = 31 := by decide +kernel
private theorem hML_o4 : buildCMid 61 59 26 255 (nmin (194 + 1) 59) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 969 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 194 61 59 26 = (159490, 17814795, 6228115) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 143 61 59 26 80 115 0 = 772279 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 143 61 59 26 80 35 772279 = 5775854 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 143 61 59 26 35 0 5775854 = 6675539 := by decide +kernel
private theorem hTR_o4 : triRankFastB 143 194 61 59 26 = 6675539 := by
  apply triRankFastB_of_chunk
  rw [show 194 + 1 = 80 + 115 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 115 = 80 + 35 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 194 61 59 26 255 4 31 cML_o4 rIL_o4 969 40 276 0 0 = (1026151, 8220798) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 194 61 59 26 255 4 31 cML_o4 rIL_o4 969 40 236 1026151 8220798 = (6021703, 78907334) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 194 61 59 26 255 4 31 cML_o4 rIL_o4 969 40 196 6021703 78907334 = (10814352, 270353714) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 194 61 59 26 255 4 31 cML_o4 rIL_o4 969 40 156 10814352 270353714 = (14078852, 527088094) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 194 61 59 26 255 4 31 cML_o4 rIL_o4 969 40 116 14078852 527088094 = (15793542, 727865023) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 194 61 59 26 255 4 31 cML_o4 rIL_o4 969 40 76 15793542 727865023 = (16168912, 784775559) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 194 61 59 26 255 4 31 cML_o4 rIL_o4 969 40 36 16168912 784775559 = (16169291, 784846686) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 194 61 59 26 255 4 31 cML_o4 rIL_o4 969 36 0 16169291 784846686 = (16169291, 784846686) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 194 61 59 26 255 4 = (16169291, 784846686) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 61 + 255 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win5.lo win5.hi 1 (win5.ones 4) = true := by
  change rowCheck 2751 2950 1 ⟨143, 194, 61, 59, 26, 4, 391971⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Window 5, o5
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 696, 724, 751, 777, 802, 826, 849, 871, 892, 912, 931, 949, 966, 982, 997, 1011, 1024, 1036, 1047, 1057, 1066, 1074, 1081, 1087, 1092, 1096, 1099]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077]
private theorem hMF_o5 : cFastB 65 64 28 272 64 65 = 1101 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1101 = 33 := by decide +kernel
private theorem hML_o5 : buildCMid 65 64 28 272 (nmin (207 + 1) 64) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1101 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 207 65 64 28 = (193258, 23035494, 8061666) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 152 65 64 28 80 128 0 = 798927 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 152 65 64 28 80 48 798927 = 6429591 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 152 65 64 28 48 0 6429591 = 8548661 := by decide +kernel
private theorem hTR_o5 : triRankFastB 152 207 65 64 28 = 8548661 := by
  apply triRankFastB_of_chunk
  rw [show 207 + 1 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 207 65 64 28 272 5 33 cML_o5 rIL_o5 1101 40 297 0 0 = (1097551, 9887617) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 207 65 64 28 272 5 33 cML_o5 rIL_o5 1101 40 257 1097551 9887617 = (6844363, 92772213) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 207 65 64 28 272 5 33 cML_o5 rIL_o5 1101 40 217 6844363 92772213 = (12861560, 322047470) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 207 65 64 28 272 5 33 cML_o5 rIL_o5 1101 40 177 12861560 322047470 = (17160540, 650684530) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 207 65 64 28 272 5 33 cML_o5 rIL_o5 1101 40 137 17160540 650684530 = (19697920, 943563190) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 207 65 64 28 272 5 33 cML_o5 rIL_o5 1101 40 97 19697920 943563190 = (20557645, 1074196765) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 207 65 64 28 272 5 33 cML_o5 rIL_o5 1101 40 57 20557645 1074196765 = (20592010, 1080541343) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 207 65 64 28 272 5 33 cML_o5 rIL_o5 1101 40 17 20592010 1080541343 = (20592010, 1080541343) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 207 65 64 28 272 5 33 cML_o5 rIL_o5 1101 17 0 20592010 1080541343 = (20592010, 1080541343) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 207 65 64 28 272 5 = (20592010, 1080541343) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 65 + 272 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win5.lo win5.hi 1 (win5.ones 5) = true := by
  change rowCheck 2751 2950 1 ⟨152, 207, 65, 64, 28, 5, 20323⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Window 5, o6
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 805, 834, 862, 889, 915, 940, 964, 987, 1009, 1030, 1050, 1069, 1087, 1104, 1120, 1135, 1149, 1162, 1174, 1185, 1195, 1204, 1212, 1219, 1225, 1230, 1234, 1237, 1239]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233]
private theorem hMF_o6 : cFastB 69 69 30 284 69 69 = 1240 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1240 = 35 := by decide +kernel
private theorem hML_o6 : buildCMid 69 69 30 284 (nmin (215 + 1) 69) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1240 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 215 69 69 30 = (225060, 27944020, 9975800) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 158 69 69 30 80 136 0 = 887979 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 158 69 69 30 80 56 887979 = 7118610 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 158 69 69 30 56 0 7118610 = 10315115 := by decide +kernel
private theorem hTR_o6 : triRankFastB 158 215 69 69 30 = 10315115 := by
  apply triRankFastB_of_chunk
  rw [show 215 + 1 = 80 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 136 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 215 69 69 30 284 6 35 cML_o6 rIL_o6 1240 40 313 0 0 = (1139201, 11400541) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 215 69 69 30 284 6 35 cML_o6 rIL_o6 1240 40 273 1139201 11400541 = (7429232, 104689141) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 215 69 69 30 284 6 35 cML_o6 rIL_o6 1240 40 233 7429232 104689141 = (14596865, 365257327) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 215 69 69 30 284 6 35 cML_o6 rIL_o6 1240 40 193 14596865 365257327 = (19856024, 755156579) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 215 69 69 30 284 6 35 cML_o6 rIL_o6 1240 40 153 19856024 755156579 = (23131184, 1126332539) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 215 69 69 30 284 6 35 cML_o6 rIL_o6 1240 40 113 23131184 1126332539 = (24465114, 1327380138) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 215 69 69 30 284 6 35 cML_o6 rIL_o6 1240 40 73 24465114 1327380138 = (24586760, 1349734235) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 215 69 69 30 284 6 35 cML_o6 rIL_o6 1240 40 33 24586760 1349734235 = (24586760, 1349734235) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 215 69 69 30 284 6 35 cML_o6 rIL_o6 1240 33 0 24586760 1349734235 = (24586760, 1349734235) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 215 69 69 30 284 6 = (24586760, 1349734235) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 69 + 284 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win5.lo win5.hi 1 (win5.ones 6) = true := by
  change rowCheck 2751 2950 1 ⟨158, 215, 69, 69, 30, 6, 570497⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Window 5, o7
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 890, 921, 951, 980, 1008, 1035, 1061, 1086, 1110, 1133, 1155, 1176, 1196, 1215, 1233, 1250, 1266, 1281, 1295, 1308, 1320, 1331, 1341, 1350, 1358, 1365, 1371, 1376, 1380]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360]
private theorem hMF_o7 : cFastB 73 71 32 303 71 73 = 1383 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1383 = 37 := by decide +kernel
private theorem hML_o7 : buildCMid 73 71 32 303 (nmin (230 + 1) 71) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1383 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 230 73 71 32 = (269101, 35684535, 12625025) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 169 73 71 32 80 151 0 = 905490 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 169 73 71 32 80 71 905490 = 7515636 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 169 73 71 32 71 0 7515636 = 13215490 := by decide +kernel
private theorem hTR_o7 : triRankFastB 169 230 73 71 32 = 13215490 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 80 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 151 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 230 73 71 32 303 7 37 cML_o7 rIL_o7 1383 40 336 0 0 = (1222501, 13453788) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 230 73 71 32 303 7 37 cML_o7 rIL_o7 1383 40 296 1222501 13453788 = (8258169, 121701118) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 230 73 71 32 303 7 37 cML_o7 rIL_o7 1383 40 256 8258169 121701118 = (17069492, 428521959) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 230 73 71 32 303 7 37 cML_o7 rIL_o7 1383 40 216 17069492 428521959 = (23786317, 912185336) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 230 73 71 32 303 7 37 cML_o7 rIL_o7 1383 40 176 23786317 912185336 = (28290417, 1414119016) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 230 73 71 32 303 7 37 cML_o7 rIL_o7 1383 40 136 28290417 1414119016 = (30586607, 1758145968) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 230 73 71 32 303 7 37 cML_o7 rIL_o7 1383 40 96 30586607 1758145968 = (31070067, 1847569467) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 230 73 71 32 303 7 37 cML_o7 rIL_o7 1383 40 56 31070067 1847569467 = (31070673, 1847704364) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 230 73 71 32 303 7 37 cML_o7 rIL_o7 1383 40 16 31070673 1847704364 = (31070673, 1847704364) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 230 73 71 32 303 7 37 cML_o7 rIL_o7 1383 16 0 31070673 1847704364 = (31070673, 1847704364) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 230 73 71 32 303 7 = (31070673, 1847704364) := by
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
private theorem row_o7_ok : rowCheck win5.lo win5.hi 1 (win5.ones 7) = true := by
  change rowCheck 2751 2950 1 ⟨169, 230, 73, 71, 32, 7, 107036⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Window 5, o8
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1092, 1131, 1170, 1209, 1248, 1287, 1326, 1365, 1404, 1443, 1482, 1521, 1560, 1599, 1637, 1674, 1710, 1745, 1779, 1812, 1844, 1875, 1905, 1934, 1962, 1989, 2015, 2040, 2064, 2087, 2109, 2130, 2150, 2169, 2187, 2204, 2220, 2235, 2249, 2262, 2274, 2285, 2295, 2304, 2312, 2319, 2325, 2330, 2334, 2337, 2339]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956, 991, 1026, 1062, 1098, 1135, 1172, 1210, 1248, 1287, 1326, 1366, 1406, 1447, 1488, 1530, 1572, 1615, 1658, 1702, 1746, 1791, 1836, 1882, 1928, 1975, 2022, 2070, 2118, 2167, 2216, 2266, 2316]
private theorem hMF_o8 : cFastB 97 97 38 406 97 97 = 2340 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2340 = 48 := by decide +kernel
private theorem hML_o8 : buildCMid 97 97 38 406 (nmin (309 + 1) 97) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 12 2340 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 309 97 97 38 = (611910, 108879810, 37722100) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 227 97 97 38 80 230 0 = 1088699 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 227 97 97 38 80 150 1088699 = 9419639 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 227 97 97 38 80 70 9419639 = 30868638 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 227 97 97 38 70 0 30868638 = 40382325 := by decide +kernel
private theorem hTR_o8 : triRankFastB 227 309 97 97 38 = 40382325 := by
  apply triRankFastB_of_chunk
  rw [show 309 + 1 = 80 + 230 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 230 = 80 + 150 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 150 = 80 + 70 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 309 97 97 38 406 12 48 cML_o8 rIL_o8 2340 40 463 0 0 = (1662801, 26599179) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 309 97 97 38 406 12 48 cML_o8 rIL_o8 2340 40 423 1662801 26599179 = (11776479, 228461566) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 309 97 97 38 406 12 48 cML_o8 rIL_o8 2340 40 383 11776479 228461566 = (32341981, 818853944) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 309 97 97 38 406 12 48 cML_o8 rIL_o8 2340 40 343 32341981 818853944 = (51384745, 1917285610) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 309 97 97 38 406 12 48 cML_o8 rIL_o8 2340 40 303 51384745 1917285610 = (66766385, 3401465730) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 309 97 97 38 406 12 48 cML_o8 rIL_o8 2340 40 263 66766385 3401465730 = (78404025, 4987361050) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 309 97 97 38 406 12 48 cML_o8 rIL_o8 2340 40 223 78404025 4987361050 = (86297665, 6375451570) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 309 97 97 38 406 12 48 cML_o8 rIL_o8 2340 40 183 86297665 6375451570 = (90464300, 7270164375) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 309 97 97 38 406 12 48 cML_o8 rIL_o8 2340 40 143 90464300 7270164375 = (91566780, 7548286094) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 309 97 97 38 406 12 48 cML_o8 rIL_o8 2340 40 103 91566780 7548286094 = (91586744, 7554061405) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 309 97 97 38 406 12 48 cML_o8 rIL_o8 2340 40 63 91586744 7554061405 = (91586744, 7554061405) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 309 97 97 38 406 12 48 cML_o8 rIL_o8 2340 40 23 91586744 7554061405 = (91586744, 7554061405) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 309 97 97 38 406 12 48 cML_o8 rIL_o8 2340 23 0 91586744 7554061405 = (91586744, 7554061405) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 309 97 97 38 406 12 = (91586744, 7554061405) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 97 + 406 = 40 + 463 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 463 = 40 + 423 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 423 = 40 + 383 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 383 = 40 + 343 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 343 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win5.lo win5.hi 1 (win5.ones 8) = true := by
  change rowCheck 2751 2950 1 ⟨227, 309, 97, 97, 38, 12, 42906⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Window 5, h0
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
private theorem row_h0_ok : rowCheck win5.lo win5.hi 2 (win5.h0) = true := by
  change rowCheck 2751 2950 2 ⟨35, 48, 14, 14, 6, 1, 88⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Window 5, h1
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819]
private theorem hMF_h1 : cFastB 56 55 25 230 55 56 = 831 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 831 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 56 55 25 230 (nmin (174 + 1) 55) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 18 831 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 174 56 55 25 = (122185, 12280155, 4398945) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 128 56 55 25 80 95 0 = 751238 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 128 56 55 25 80 15 751238 = 4467933 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 128 56 55 25 15 0 4467933 = 4547833 := by decide +kernel
private theorem hTR_h1 : triRankFastB 128 174 56 55 25 = 4547833 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 174 56 55 25 230 18 28 cML_h1 rIL_h1 831 40 246 0 0 = (823851, 18141786) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 174 56 55 25 230 18 28 cML_h1 rIL_h1 831 40 206 823851 18141786 = (4286178, 128266067) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 174 56 55 25 230 18 28 cML_h1 rIL_h1 831 40 166 4286178 128266067 = (6913278, 303558587) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 174 56 55 25 230 18 28 cML_h1 rIL_h1 831 40 126 6913278 303558587 = (8210794, 440340483) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 174 56 55 25 230 18 28 cML_h1 rIL_h1 831 40 86 8210794 440340483 = (8392566, 465627444) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 174 56 55 25 230 18 28 cML_h1 rIL_h1 831 40 46 8392566 465627444 = (8392566, 465627444) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 174 56 55 25 230 18 28 cML_h1 rIL_h1 831 40 6 8392566 465627444 = (8392566, 465627444) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 174 56 55 25 230 18 28 cML_h1 rIL_h1 831 6 0 8392566 465627444 = (8392566, 465627444) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 174 56 55 25 230 18 = (8392566, 465627444) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 56 + 230 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win5.lo win5.hi 2 (win5.h1) = true := by
  change rowCheck 2751 2950 2 ⟨128, 174, 56, 55, 25, 18, 170⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win5_ok : windowCheck win5 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
