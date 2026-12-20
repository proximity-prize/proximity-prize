import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet12 : Device := ⟨⟨150, 205, 61, 61, 26, 43, 225⟩, 8500000, 20⟩

private def cML_z12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 647, 672, 696, 719, 741, 762, 782, 801, 819, 836, 852, 867, 881, 894, 906, 917, 927, 936, 944, 951, 957, 962, 966, 969, 971]
private def rIL_z12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814, 852, 891, 930, 970]
private theorem hMF_z12 : cFastB 61 61 26 266 61 61 = 972 := by decide +kernel
private theorem hsB_z12 : Nat.sqrt 972 = 31 := by decide +kernel
private theorem hML_z12 : buildCMid 61 61 26 266 (nmin (205 + 1) 61) 0 = cML_z12 := by decide +kernel
private theorem hRL_z12 : buildRInf 20 972 200 1 = rIL_z12 := by decide +kernel
private theorem hPK_z12_0 : pluckerChunk 205 61 61 26 266 20 31 cML_z12 rIL_z12 972 40 287 0 0 = (996401, 23926019) := by decide +kernel
private theorem hPK_z12_1 : pluckerChunk 205 61 61 26 266 20 31 cML_z12 rIL_z12 972 40 247 996401 23926019 = (5771083, 176480842) := by decide +kernel
private theorem hPK_z12_2 : pluckerChunk 205 61 61 26 266 20 31 cML_z12 rIL_z12 972 40 207 5771083 176480842 = (10040843, 453331642) := by decide +kernel
private theorem hPK_z12_3 : pluckerChunk 205 61 61 26 266 20 31 cML_z12 rIL_z12 972 40 167 10040843 453331642 = (12755403, 736617642) := by decide +kernel
private theorem hPK_z12_4 : pluckerChunk 205 61 61 26 266 20 31 cML_z12 rIL_z12 972 40 127 12755403 736617642 = (13917927, 902405177) := by decide +kernel
private theorem hPK_z12_5 : pluckerChunk 205 61 61 26 266 20 31 cML_z12 rIL_z12 972 40 87 13917927 902405177 = (14003628, 917522560) := by decide +kernel
private theorem hPK_z12_6 : pluckerChunk 205 61 61 26 266 20 31 cML_z12 rIL_z12 972 40 47 14003628 917522560 = (14003628, 917522560) := by decide +kernel
private theorem hPK_z12_7 : pluckerChunk 205 61 61 26 266 20 31 cML_z12 rIL_z12 972 40 7 14003628 917522560 = (14003628, 917522560) := by decide +kernel
private theorem hPK_z12_8 : pluckerChunk 205 61 61 26 266 20 31 cML_z12 rIL_z12 972 7 0 14003628 917522560 = (14003628, 917522560) := by decide +kernel
private theorem hPK_z12 : pluckerUGFast 205 61 61 26 266 20 = (14003628, 917522560) := by
  apply pluckerUGFast_of_chunk hMF_z12 hsB_z12 hML_z12 hRL_z12
  rw [show 61 + 266 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_z12_0]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_z12_1]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_z12_2]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_z12_3]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_z12_4]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_z12_5]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_z12_6]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_z12_7]
  exact hPK_z12_8
private def cML_v12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 647, 672, 696, 719, 741, 762, 782, 801, 819, 836, 852, 867, 881, 894, 906, 917, 927, 936, 944, 951, 957, 962, 966, 969, 971]
private def rIL_v12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem hMF_v12 : cFastB 61 61 26 266 61 61 = 972 := by decide +kernel
private theorem hsB_v12 : Nat.sqrt 972 = 31 := by decide +kernel
private theorem hML_v12 : buildCMid 61 61 26 266 (nmin (205 + 1) 61) 0 = cML_v12 := by decide +kernel
private theorem hRL_v12 : buildRInf 43 972 200 1 = rIL_v12 := by decide +kernel
private theorem hTS_v12 : triStatsFast 205 61 61 26 = (170586, 20004570, 6681690) := by decide +kernel
private theorem hTR_v12_0 : triRankChunk 150 61 61 26 80 126 0 = 662791 := by decide +kernel
private theorem hTR_v12_1 : triRankChunk 150 61 61 26 80 46 662791 = 5640177 := by decide +kernel
private theorem hTR_v12_2 : triRankChunk 150 61 61 26 46 0 5640177 = 7481607 := by decide +kernel
private theorem hTR_v12 : triRankFastB 150 205 61 61 26 = 7481607 := by
  apply triRankFastB_of_chunk
  rw [show 205 + 1 = 80 + 126 by decide, triRankChunk_add, Nat.zero_add, hTR_v12_0]
  rw [show 126 = 80 + 46 by decide, triRankChunk_add, Nat.zero_add, hTR_v12_1]
  exact hTR_v12_2
private theorem hPK_v12_0 : pluckerChunk 205 61 61 26 266 43 31 cML_v12 rIL_v12 972 40 287 0 0 = (859551, 40414995) := by decide +kernel
private theorem hPK_v12_1 : pluckerChunk 205 61 61 26 266 43 31 cML_v12 rIL_v12 972 40 247 859551 40414995 = (4868407, 261941240) := by decide +kernel
private theorem hPK_v12_2 : pluckerChunk 205 61 61 26 266 43 31 cML_v12 rIL_v12 972 40 207 4868407 261941240 = (8211727, 557895440) := by decide +kernel
private theorem hPK_v12_3 : pluckerChunk 205 61 61 26 266 43 31 cML_v12 rIL_v12 972 40 167 8211727 557895440 = (9999847, 786169584) := by decide +kernel
private theorem hPK_v12_4 : pluckerChunk 205 61 61 26 266 43 31 cML_v12 rIL_v12 972 40 127 9999847 786169584 = (10363033, 845325834) := by decide +kernel
private theorem hPK_v12_5 : pluckerChunk 205 61 61 26 266 43 31 cML_v12 rIL_v12 972 40 87 10363033 845325834 = (10363033, 845325834) := by decide +kernel
private theorem hPK_v12_6 : pluckerChunk 205 61 61 26 266 43 31 cML_v12 rIL_v12 972 40 47 10363033 845325834 = (10363033, 845325834) := by decide +kernel
private theorem hPK_v12_7 : pluckerChunk 205 61 61 26 266 43 31 cML_v12 rIL_v12 972 40 7 10363033 845325834 = (10363033, 845325834) := by decide +kernel
private theorem hPK_v12_8 : pluckerChunk 205 61 61 26 266 43 31 cML_v12 rIL_v12 972 7 0 10363033 845325834 = (10363033, 845325834) := by decide +kernel
private theorem hPK_v12 : pluckerUGFast 205 61 61 26 266 43 = (10363033, 845325834) := by
  apply pluckerUGFast_of_chunk hMF_v12 hsB_v12 hML_v12 hRL_v12
  rw [show 61 + 266 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_v12_0]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_v12_1]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_v12_2]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_v12_3]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_v12_4]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_v12_5]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_v12_6]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_v12_7]
  exact hPK_v12_8

theorem entry12_2901 : proved 2901 3322 sheet12 := by
  change skewCheck 2901 3322 8500000 20 ⟨150, 205, 61, 61, 26, 43, 225⟩ = true
  exact skewCheck_of_vals hTS_v12 hTR_v12 hPK_z12 hPK_v12 (by decide +kernel)

def sheet28 : Device := ⟨⟨113, 155, 46, 46, 19, 32, 361⟩, 8500000, 15⟩

private def cML_z28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 389, 407, 424, 440, 455, 469, 482, 494, 505, 515, 524, 532, 539, 545, 550, 554, 557, 559]
private def rIL_z28 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540]
private theorem hMF_z28 : cFastB 46 46 19 201 46 46 = 560 := by decide +kernel
private theorem hsB_z28 : Nat.sqrt 560 = 23 := by decide +kernel
private theorem hML_z28 : buildCMid 46 46 19 201 (nmin (155 + 1) 46) 0 = cML_z28 := by decide +kernel
private theorem hRL_z28 : buildRInf 15 560 200 1 = rIL_z28 := by decide +kernel
private theorem hPK_z28_0 : pluckerChunk 155 46 46 19 201 15 23 cML_z28 rIL_z28 560 40 207 0 0 = (728651, 13864009) := by decide +kernel
private theorem hPK_z28_1 : pluckerChunk 155 46 46 19 201 15 23 cML_z28 rIL_z28 560 40 167 728651 13864009 = (2887751, 87383141) := by decide +kernel
private theorem hPK_z28_2 : pluckerChunk 155 46 46 19 201 15 23 cML_z28 rIL_z28 560 40 127 2887751 87383141 = (4205951, 182683741) := by decide +kernel
private theorem hPK_z28_3 : pluckerChunk 155 46 46 19 201 15 23 cML_z28 rIL_z28 560 40 87 4205951 182683741 = (4638136, 229684420) := by decide +kernel
private theorem hPK_z28_4 : pluckerChunk 155 46 46 19 201 15 23 cML_z28 rIL_z28 560 40 47 4638136 229684420 = (4642506, 230305873) := by decide +kernel
private theorem hPK_z28_5 : pluckerChunk 155 46 46 19 201 15 23 cML_z28 rIL_z28 560 40 7 4642506 230305873 = (4642506, 230305873) := by decide +kernel
private theorem hPK_z28_6 : pluckerChunk 155 46 46 19 201 15 23 cML_z28 rIL_z28 560 7 0 4642506 230305873 = (4642506, 230305873) := by decide +kernel
private theorem hPK_z28 : pluckerUGFast 155 46 46 19 201 15 = (4642506, 230305873) := by
  apply pluckerUGFast_of_chunk hMF_z28 hsB_z28 hML_z28 hRL_z28
  rw [show 46 + 201 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_z28_0]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_z28_1]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_z28_2]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_z28_3]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_z28_4]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_z28_5]
  exact hPK_z28_6
private def cML_v28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 389, 407, 424, 440, 455, 469, 482, 494, 505, 515, 524, 532, 539, 545, 550, 554, 557, 559]
private def rIL_v28 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547]
private theorem hMF_v28 : cFastB 46 46 19 201 46 46 = 560 := by decide +kernel
private theorem hsB_v28 : Nat.sqrt 560 = 23 := by decide +kernel
private theorem hML_v28 : buildCMid 46 46 19 201 (nmin (155 + 1) 46) 0 = cML_v28 := by decide +kernel
private theorem hRL_v28 : buildRInf 32 560 200 1 = rIL_v28 := by decide +kernel
private theorem hTS_v28 : triStatsFast 155 46 46 19 = (74480, 6601140, 2188550) := by decide +kernel
private theorem hTR_v28_0 : triRankChunk 113 46 46 19 80 76 0 = 527771 := by decide +kernel
private theorem hTR_v28_1 : triRankChunk 113 46 46 19 76 0 527771 = 2455030 := by decide +kernel
private theorem hTR_v28 : triRankFastB 113 155 46 46 19 = 2455030 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_v28_0]
  exact hTR_v28_1
private theorem hPK_v28_0 : pluckerChunk 155 46 46 19 201 32 23 cML_v28 rIL_v28 560 40 207 0 0 = (627501, 22612413) := by decide +kernel
private theorem hPK_v28_1 : pluckerChunk 155 46 46 19 201 32 23 cML_v28 rIL_v28 560 40 167 627501 22612413 = (2402246, 113695855) := by decide +kernel
private theorem hPK_v28_2 : pluckerChunk 155 46 46 19 201 32 23 cML_v28 rIL_v28 560 40 127 2402246 113695855 = (3325406, 196079974) := by decide +kernel
private theorem hPK_v28_3 : pluckerChunk 155 46 46 19 201 32 23 cML_v28 rIL_v28 560 40 87 3325406 196079974 = (3462991, 212904956) := by decide +kernel
private theorem hPK_v28_4 : pluckerChunk 155 46 46 19 201 32 23 cML_v28 rIL_v28 560 40 47 3462991 212904956 = (3462991, 212904956) := by decide +kernel
private theorem hPK_v28_5 : pluckerChunk 155 46 46 19 201 32 23 cML_v28 rIL_v28 560 40 7 3462991 212904956 = (3462991, 212904956) := by decide +kernel
private theorem hPK_v28_6 : pluckerChunk 155 46 46 19 201 32 23 cML_v28 rIL_v28 560 7 0 3462991 212904956 = (3462991, 212904956) := by decide +kernel
private theorem hPK_v28 : pluckerUGFast 155 46 46 19 201 32 = (3462991, 212904956) := by
  apply pluckerUGFast_of_chunk hMF_v28 hsB_v28 hML_v28 hRL_v28
  rw [show 46 + 201 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_v28_0]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_v28_1]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_v28_2]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_v28_3]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_v28_4]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_v28_5]
  exact hPK_v28_6

theorem entry28_2031 : proved 2031 2600 sheet28 := by
  change skewCheck 2031 2600 8500000 15 ⟨113, 155, 46, 46, 19, 32, 361⟩ = true
  exact skewCheck_of_vals hTS_v28 hTR_v28 hPK_z28 hPK_v28 (by decide +kernel)

def sheet44 : Device := ⟨⟨87, 119, 35, 35, 14, 9, 133⟩, 25000, 11⟩

private def cML_z44 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327, 329]
private def rIL_z44 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308]
private theorem hMF_z44 : cFastB 35 35 14 154 35 35 = 330 := by decide +kernel
private theorem hsB_z44 : Nat.sqrt 330 = 18 := by decide +kernel
private theorem hML_z44 : buildCMid 35 35 14 154 (nmin (119 + 1) 35) 0 = cML_z44 := by decide +kernel
private theorem hRL_z44 : buildRInf 11 330 200 1 = rIL_z44 := by decide +kernel
private theorem hPK_z44_0 : pluckerChunk 119 35 35 14 154 11 18 cML_z44 rIL_z44 330 40 149 0 0 = (513053, 7976790) := by decide +kernel
private theorem hPK_z44_1 : pluckerChunk 119 35 35 14 154 11 18 cML_z44 rIL_z44 330 40 109 513053 7976790 = (1338427, 39400038) := by decide +kernel
private theorem hPK_z44_2 : pluckerChunk 119 35 35 14 154 11 18 cML_z44 rIL_z44 330 40 69 1338427 39400038 = (1637163, 61734811) := by decide +kernel
private theorem hPK_z44_3 : pluckerChunk 119 35 35 14 154 11 18 cML_z44 rIL_z44 330 40 29 1637163 61734811 = (1641873, 62234478) := by decide +kernel
private theorem hPK_z44_4 : pluckerChunk 119 35 35 14 154 11 18 cML_z44 rIL_z44 330 29 0 1641873 62234478 = (1641873, 62234478) := by decide +kernel
private theorem hPK_z44 : pluckerUGFast 119 35 35 14 154 11 = (1641873, 62234478) := by
  apply pluckerUGFast_of_chunk hMF_z44 hsB_z44 hML_z44 hRL_z44
  rw [show 35 + 154 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_z44_0]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_z44_1]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_z44_2]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_z44_3]
  exact hPK_z44_4
private def cML_v44 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327, 329]
private def rIL_v44 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327]
private theorem hMF_v44 : cFastB 35 35 14 154 35 35 = 330 := by decide +kernel
private theorem hsB_v44 : Nat.sqrt 330 = 18 := by decide +kernel
private theorem hML_v44 : buildCMid 35 35 14 154 (nmin (119 + 1) 35) 0 = cML_v44 := by decide +kernel
private theorem hRL_v44 : buildRInf 9 330 200 1 = rIL_v44 := by decide +kernel
private theorem hTS_v44 : triStatsFast 119 35 35 14 = (33825, 2298835, 751870) := by decide +kernel
private theorem hTR_v44_0 : triRankChunk 87 35 35 14 80 40 0 = 419241 := by decide +kernel
private theorem hTR_v44_1 : triRankChunk 87 35 35 14 40 0 419241 = 865181 := by decide +kernel
private theorem hTR_v44 : triRankFastB 87 119 35 35 14 = 865181 := by
  apply triRankFastB_of_chunk
  rw [show 119 + 1 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_v44_0]
  exact hTR_v44_1
private theorem hPK_v44_0 : pluckerChunk 119 35 35 14 154 9 18 cML_v44 rIL_v44 330 40 149 0 0 = (524613, 7088958) := by decide +kernel
private theorem hPK_v44_1 : pluckerChunk 119 35 35 14 154 9 18 cML_v44 rIL_v44 330 40 109 524613 7088958 = (1382965, 37667933) := by decide +kernel
private theorem hPK_v44_2 : pluckerChunk 119 35 35 14 154 9 18 cML_v44 rIL_v44 330 40 69 1382965 37667933 = (1714270, 61735483) := by decide +kernel
private theorem hPK_v44_3 : pluckerChunk 119 35 35 14 154 9 18 cML_v44 rIL_v44 330 40 29 1714270 61735483 = (1723559, 62696329) := by decide +kernel
private theorem hPK_v44_4 : pluckerChunk 119 35 35 14 154 9 18 cML_v44 rIL_v44 330 29 0 1723559 62696329 = (1723559, 62696329) := by decide +kernel
private theorem hPK_v44 : pluckerUGFast 119 35 35 14 154 9 = (1723559, 62696329) := by
  apply pluckerUGFast_of_chunk hMF_v44 hsB_v44 hML_v44 hRL_v44
  rw [show 35 + 154 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_v44_0]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_v44_1]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_v44_2]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_v44_3]
  exact hPK_v44_4

theorem entry44_2031 : proved 2031 2600 sheet44 := by
  change skewCheck 2031 2600 25000 11 ⟨87, 119, 35, 35, 14, 9, 133⟩ = true
  exact skewCheck_of_vals hTS_v44 hTR_v44 hPK_z44 hPK_v44 (by decide +kernel)

def sheet60 : Device := ⟨⟨70, 95, 29, 29, 12, 7, 97⟩, 25000, 9⟩

private def cML_z60 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_z60 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226]
private theorem hMF_z60 : cFastB 29 29 12 124 29 29 = 234 := by decide +kernel
private theorem hsB_z60 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem hML_z60 : buildCMid 29 29 12 124 (nmin (95 + 1) 29) 0 = cML_z60 := by decide +kernel
private theorem hRL_z60 : buildRInf 9 234 200 1 = rIL_z60 := by decide +kernel
private theorem hPK_z60_0 : pluckerChunk 95 29 29 12 124 9 15 cML_z60 rIL_z60 234 40 113 0 0 = (336749, 5024098) := by decide +kernel
private theorem hPK_z60_1 : pluckerChunk 95 29 29 12 124 9 15 cML_z60 rIL_z60 234 40 73 336749 5024098 = (695029, 19350798) := by decide +kernel
private theorem hPK_z60_2 : pluckerChunk 95 29 29 12 124 9 15 cML_z60 rIL_z60 234 40 33 695029 19350798 = (736644, 22304795) := by decide +kernel
private theorem hPK_z60_3 : pluckerChunk 95 29 29 12 124 9 15 cML_z60 rIL_z60 234 33 0 736644 22304795 = (736644, 22304795) := by decide +kernel
private theorem hPK_z60 : pluckerUGFast 95 29 29 12 124 9 = (736644, 22304795) := by
  apply pluckerUGFast_of_chunk hMF_z60 hsB_z60 hML_z60 hRL_z60
  rw [show 29 + 124 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_z60_0]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_z60_1]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_z60_2]
  exact hPK_z60_3
private def cML_v60 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_v60 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222]
private theorem hMF_v60 : cFastB 29 29 12 124 29 29 = 234 := by decide +kernel
private theorem hsB_v60 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem hML_v60 : buildCMid 29 29 12 124 (nmin (95 + 1) 29) 0 = cML_v60 := by decide +kernel
private theorem hRL_v60 : buildRInf 7 234 200 1 = rIL_v60 := by decide +kernel
private theorem hTS_v60 : triStatsFast 95 29 29 12 = (19071, 1039350, 351715) := by decide +kernel
private theorem hTR_v60_0 : triRankChunk 70 29 29 12 80 16 0 = 347610 := by decide +kernel
private theorem hTR_v60_1 : triRankChunk 70 29 29 12 16 0 347610 = 394995 := by decide +kernel
private theorem hTR_v60 : triRankFastB 70 95 29 29 12 = 394995 := by
  apply triRankFastB_of_chunk
  rw [show 95 + 1 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_v60_0]
  exact hTR_v60_1
private theorem hPK_v60_0 : pluckerChunk 95 29 29 12 124 7 15 cML_v60 rIL_v60 234 40 113 0 0 = (347443, 4437597) := by decide +kernel
private theorem hPK_v60_1 : pluckerChunk 95 29 29 12 124 7 15 cML_v60 rIL_v60 234 40 73 347443 4437597 = (729762, 18802463) := by decide +kernel
private theorem hPK_v60_2 : pluckerChunk 95 29 29 12 124 7 15 cML_v60 rIL_v60 234 40 33 729762 18802463 = (783617, 22520074) := by decide +kernel
private theorem hPK_v60_3 : pluckerChunk 95 29 29 12 124 7 15 cML_v60 rIL_v60 234 33 0 783617 22520074 = (783617, 22520074) := by decide +kernel
private theorem hPK_v60 : pluckerUGFast 95 29 29 12 124 7 = (783617, 22520074) := by
  apply pluckerUGFast_of_chunk hMF_v60 hsB_v60 hML_v60 hRL_v60
  rw [show 29 + 124 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_v60_0]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_v60_1]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_v60_2]
  exact hPK_v60_3

theorem entry60_3001 : proved 3001 3322 sheet60 := by
  change skewCheck 3001 3322 25000 9 ⟨70, 95, 29, 29, 12, 7, 97⟩ = true
  exact skewCheck_of_vals hTS_v60 hTR_v60 hPK_z60 hPK_v60 (by decide +kernel)


theorem entry60_3201 : proved 3201 3322 sheet60 := by
  change skewCheck 3201 3322 25000 9 ⟨70, 95, 29, 29, 12, 7, 97⟩ = true
  exact skewCheck_of_vals hTS_v60 hTR_v60 hPK_z60 hPK_v60 (by decide +kernel)

def sheet76 : Device := ⟨⟨55, 75, 21, 21, 7, 3, 135⟩, 25000, 7⟩

private def cML_z76 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_z76 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112]
private theorem hMF_z76 : cFastB 21 21 7 96 21 21 = 120 := by decide +kernel
private theorem hsB_z76 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_z76 : buildCMid 21 21 7 96 (nmin (75 + 1) 21) 0 = cML_z76 := by decide +kernel
private theorem hRL_z76 : buildRInf 7 120 200 1 = rIL_z76 := by decide +kernel
private theorem hPK_z76_0 : pluckerChunk 75 21 21 7 96 7 10 cML_z76 rIL_z76 120 40 77 0 0 = (159794, 2505448) := by decide +kernel
private theorem hPK_z76_1 : pluckerChunk 75 21 21 7 96 7 10 cML_z76 rIL_z76 120 40 37 159794 2505448 = (241035, 5884748) := by decide +kernel
private theorem hPK_z76_2 : pluckerChunk 75 21 21 7 96 7 10 cML_z76 rIL_z76 120 37 0 241035 5884748 = (241043, 5885337) := by decide +kernel
private theorem hPK_z76 : pluckerUGFast 75 21 21 7 96 7 = (241043, 5885337) := by
  apply pluckerUGFast_of_chunk hMF_z76 hsB_z76 hML_z76 hRL_z76
  rw [show 21 + 96 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_z76_0]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_z76_1]
  exact hPK_z76_2
private def cML_v76 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_v76 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114]
private theorem hMF_v76 : cFastB 21 21 7 96 21 21 = 120 := by decide +kernel
private theorem hsB_v76 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_v76 : buildCMid 21 21 7 96 (nmin (75 + 1) 21) 0 = cML_v76 := by decide +kernel
private theorem hRL_v76 : buildRInf 3 120 200 1 = rIL_v76 := by decide +kernel
private theorem hTS_v76 : triStatsFast 75 21 21 7 = (7860, 334580, 101668) := by decide +kernel
private theorem hTR_v76_0 : triRankChunk 55 21 21 7 76 0 0 = 129584 := by decide +kernel
private theorem hTR_v76 : triRankFastB 55 75 21 21 7 = 129584 := by
  apply triRankFastB_of_chunk
  exact hTR_v76_0
private theorem hPK_v76_0 : pluckerChunk 75 21 21 7 96 3 10 cML_v76 rIL_v76 120 40 77 0 0 = (175261, 1935454) := by decide +kernel
private theorem hPK_v76_1 : pluckerChunk 75 21 21 7 96 3 10 cML_v76 rIL_v76 120 40 37 175261 1935454 = (281902, 5935571) := by decide +kernel
private theorem hPK_v76_2 : pluckerChunk 75 21 21 7 96 3 10 cML_v76 rIL_v76 120 37 0 281902 5935571 = (282996, 6008513) := by decide +kernel
private theorem hPK_v76 : pluckerUGFast 75 21 21 7 96 3 = (282996, 6008513) := by
  apply pluckerUGFast_of_chunk hMF_v76 hsB_v76 hML_v76 hRL_v76
  rw [show 21 + 96 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_v76_0]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_v76_1]
  exact hPK_v76_2

theorem entry76_2901 : proved 2901 3322 sheet76 := by
  change skewCheck 2901 3322 25000 7 ⟨55, 75, 21, 21, 7, 3, 135⟩ = true
  exact skewCheck_of_vals hTS_v76 hTR_v76 hPK_z76 hPK_v76 (by decide +kernel)

def sheet92 : Device := ⟨⟨47, 64, 17, 17, 5, 1, 163⟩, 25000, 5⟩

private def cML_z92 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 68, 72, 75, 77]
private def rIL_z92 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem hMF_z92 : cFastB 17 17 5 81 17 17 = 78 := by decide +kernel
private theorem hsB_z92 : Nat.sqrt 78 = 8 := by decide +kernel
private theorem hML_z92 : buildCMid 17 17 5 81 (nmin (64 + 1) 17) 0 = cML_z92 := by decide +kernel
private theorem hRL_z92 : buildRInf 5 78 200 1 = rIL_z92 := by decide +kernel
private theorem hPK_z92_0 : pluckerChunk 64 17 17 5 81 5 8 cML_z92 rIL_z92 78 40 58 0 0 = (93455, 1396548) := by decide +kernel
private theorem hPK_z92_1 : pluckerChunk 64 17 17 5 81 5 8 cML_z92 rIL_z92 78 40 18 93455 1396548 = (120225, 2458266) := by decide +kernel
private theorem hPK_z92_2 : pluckerChunk 64 17 17 5 81 5 8 cML_z92 rIL_z92 78 18 0 120225 2458266 = (120225, 2458266) := by decide +kernel
private theorem hPK_z92 : pluckerUGFast 64 17 17 5 81 5 = (120225, 2458266) := by
  apply pluckerUGFast_of_chunk hMF_z92 hsB_z92 hML_z92 hRL_z92
  rw [show 17 + 81 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_z92_0]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_z92_1]
  exact hPK_z92_2
private def cML_v92 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 68, 72, 75, 77]
private def rIL_v92 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_v92 : cFastB 17 17 5 81 17 17 = 78 := by decide +kernel
private theorem hsB_v92 : Nat.sqrt 78 = 8 := by decide +kernel
private theorem hML_v92 : buildCMid 17 17 5 81 (nmin (64 + 1) 17) 0 = cML_v92 := by decide +kernel
private theorem hRL_v92 : buildRInf 1 78 200 1 = rIL_v92 := by decide +kernel
private theorem hTS_v92 : triStatsFast 64 17 17 5 = (4407, 159094, 45180) := by decide +kernel
private theorem hTR_v92_0 : triRankChunk 47 17 17 5 65 0 0 = 62958 := by decide +kernel
private theorem hTR_v92 : triRankFastB 47 64 17 17 5 = 62958 := by
  apply triRankFastB_of_chunk
  exact hTR_v92_0
private theorem hPK_v92_0 : pluckerChunk 64 17 17 5 81 1 8 cML_v92 rIL_v92 78 40 58 0 0 = (106008, 1048171) := by decide +kernel
private theorem hPK_v92_1 : pluckerChunk 64 17 17 5 81 1 8 cML_v92 rIL_v92 78 40 18 106008 1048171 = (147479, 2510713) := by decide +kernel
private theorem hPK_v92_2 : pluckerChunk 64 17 17 5 81 1 8 cML_v92 rIL_v92 78 18 0 147479 2510713 = (147479, 2510713) := by decide +kernel
private theorem hPK_v92 : pluckerUGFast 64 17 17 5 81 1 = (147479, 2510713) := by
  apply pluckerUGFast_of_chunk hMF_v92 hsB_v92 hML_v92 hRL_v92
  rw [show 17 + 81 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_v92_0]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_v92_1]
  exact hPK_v92_2

theorem entry92_2901 : proved 2901 3322 sheet92 := by
  change skewCheck 2901 3322 25000 5 ⟨47, 64, 17, 17, 5, 1, 163⟩ = true
  exact skewCheck_of_vals hTS_v92 hTR_v92 hPK_z92 hPK_v92 (by decide +kernel)

def sheet108 : Device := ⟨⟨40, 54, 17, 17, 7, 1, 86⟩, 85, 0⟩

private def cML_z108 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_z108 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem hMF_z108 : cFastB 17 17 7 71 17 17 = 88 := by decide +kernel
private theorem hsB_z108 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_z108 : buildCMid 17 17 7 71 (nmin (54 + 1) 17) 0 = cML_z108 := by decide +kernel
private theorem hRL_z108 : buildRInf 0 88 200 1 = rIL_z108 := by decide +kernel
private theorem hPK_z108_0 : pluckerChunk 54 17 17 7 71 0 9 cML_z108 rIL_z108 88 40 48 0 0 = (97626, 750690) := by decide +kernel
private theorem hPK_z108_1 : pluckerChunk 54 17 17 7 71 0 9 cML_z108 rIL_z108 88 40 8 97626 750690 = (127159, 1630804) := by decide +kernel
private theorem hPK_z108_2 : pluckerChunk 54 17 17 7 71 0 9 cML_z108 rIL_z108 88 8 0 127159 1630804 = (127159, 1630804) := by decide +kernel
private theorem hPK_z108 : pluckerUGFast 54 17 17 7 71 0 = (127159, 1630804) := by
  apply pluckerUGFast_of_chunk hMF_z108 hsB_z108 hML_z108 hRL_z108
  rw [show 17 + 71 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_z108_0]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_z108_1]
  exact hPK_z108_2
private def cML_v108 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_v108 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem hMF_v108 : cFastB 17 17 7 71 17 17 = 88 := by decide +kernel
private theorem hsB_v108 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_v108 : buildCMid 17 17 7 71 (nmin (54 + 1) 17) 0 = cML_v108 := by decide +kernel
private theorem hRL_v108 : buildRInf 1 88 200 1 = rIL_v108 := by decide +kernel
private theorem hTS_v108 : triStatsFast 54 17 17 7 = (4092, 127204, 43856) := by decide +kernel
private theorem hTR_v108_0 : triRankChunk 40 17 17 7 55 0 0 = 48984 := by decide +kernel
private theorem hTR_v108 : triRankFastB 40 54 17 17 7 = 48984 := by
  apply triRankFastB_of_chunk
  exact hTR_v108_0
private theorem hPK_v108_0 : pluckerChunk 54 17 17 7 71 1 9 cML_v108 rIL_v108 88 40 48 0 0 = (93000, 861734) := by decide +kernel
private theorem hPK_v108_1 : pluckerChunk 54 17 17 7 71 1 9 cML_v108 rIL_v108 88 40 8 93000 861734 = (117200, 1624068) := by decide +kernel
private theorem hPK_v108_2 : pluckerChunk 54 17 17 7 71 1 9 cML_v108 rIL_v108 88 8 0 117200 1624068 = (117200, 1624068) := by decide +kernel
private theorem hPK_v108 : pluckerUGFast 54 17 17 7 71 1 = (117200, 1624068) := by
  apply pluckerUGFast_of_chunk hMF_v108 hsB_v108 hML_v108 hRL_v108
  rw [show 17 + 71 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_v108_0]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_v108_1]
  exact hPK_v108_2

theorem entry108_2601 : proved 2601 2900 sheet108 := by
  change skewCheck 2601 2900 85 0 ⟨40, 54, 17, 17, 7, 1, 86⟩ = true
  exact skewCheck_of_vals hTS_v108 hTR_v108 hPK_z108 hPK_v108 (by decide +kernel)


end Koala7039.Projection.Cases
