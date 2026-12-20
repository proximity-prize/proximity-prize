import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
namespace Koala7039.Projection
open Koala7000.MiddleBanks
def device5 : Device := ⟨⟨168, 231, 64, 64, 23, 64, 795⟩, 25000000, 23⟩

private def cML_z5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 684, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005, 1007]
private def rIL_z5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853, 894, 936, 978]
private theorem hMF_z5 : cFastB 64 64 23 295 64 64 = 1008 := by decide +kernel
private theorem hsB_z5 : Nat.sqrt 1008 = 31 := by decide +kernel
private theorem hML_z5 : buildCMid 64 64 23 295 (nmin (231 + 1) 64) 0 = cML_z5 := by decide +kernel
private theorem hRL_z5 : buildRInf 23 1008 200 1 = rIL_z5 := by decide +kernel
private theorem hPK_z5_0 : pluckerChunk 231 64 64 23 295 23 31 cML_z5 rIL_z5 1008 40 319 0 0 = (1133251, 30606469) := by decide +kernel
private theorem hPK_z5_1 : pluckerChunk 231 64 64 23 295 23 31 cML_z5 rIL_z5 1008 40 279 1133251 30606469 = (6711480, 222971217) := by decide +kernel
private theorem hPK_z5_2 : pluckerChunk 231 64 64 23 295 23 31 cML_z5 rIL_z5 1008 40 239 6711480 222971217 = (12070000, 579394017) := by decide +kernel
private theorem hPK_z5_3 : pluckerChunk 231 64 64 23 295 23 31 cML_z5 rIL_z5 1008 40 199 12070000 579394017 = (15815720, 977426417) := by decide +kernel
private theorem hPK_z5_4 : pluckerChunk 231 64 64 23 295 23 31 cML_z5 rIL_z5 1008 40 159 15815720 977426417 = (17948640, 1288044417) := by decide +kernel
private theorem hPK_z5_5 : pluckerChunk 231 64 64 23 295 23 31 cML_z5 rIL_z5 1008 40 119 17948640 1288044417 = (18534086, 1394832780) := by decide +kernel
private theorem hPK_z5_6 : pluckerChunk 231 64 64 23 295 23 31 cML_z5 rIL_z5 1008 40 79 18534086 1394832780 = (18536175, 1395293156) := by decide +kernel
private theorem hPK_z5_7 : pluckerChunk 231 64 64 23 295 23 31 cML_z5 rIL_z5 1008 40 39 18536175 1395293156 = (18536175, 1395293156) := by decide +kernel
private theorem hPK_z5_8 : pluckerChunk 231 64 64 23 295 23 31 cML_z5 rIL_z5 1008 39 0 18536175 1395293156 = (18536175, 1395293156) := by decide +kernel
private theorem hPK_z5 : pluckerUGFast 231 64 64 23 295 23 = (18536175, 1395293156) := by
  apply pluckerUGFast_of_chunk hMF_z5 hsB_z5 hML_z5 hRL_z5
  rw [show 64 + 295 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_0]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_1]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_2]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_3]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_4]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_5]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_6]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_7]
  exact hPK_z5_8
private def cML_v5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 684, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005, 1007]
private def rIL_v5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem hMF_v5 : cFastB 64 64 23 295 64 64 = 1008 := by decide +kernel
private theorem hsB_v5 : Nat.sqrt 1008 = 31 := by decide +kernel
private theorem hML_v5 : buildCMid 64 64 23 295 (nmin (231 + 1) 64) 0 = cML_v5 := by decide +kernel
private theorem hRL_v5 : buildRInf 64 1008 200 1 = rIL_v5 := by decide +kernel
private theorem hTS_v5 : triStatsFast 231 64 64 23 = (201600, 26412204, 8113208) := by decide +kernel
private theorem hTR_v5_0 : triRankChunk 168 64 64 23 80 152 0 = 520076 := by decide +kernel
private theorem hTR_v5_1 : triRankChunk 168 64 64 23 80 72 520076 = 5155032 := by decide +kernel
private theorem hTR_v5_2 : triRankChunk 168 64 64 23 72 0 5155032 = 9950508 := by decide +kernel
private theorem hTR_v5 : triRankFastB 168 231 64 64 23 = 9950508 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 80 + 152 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_0]
  rw [show 152 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_1]
  exact hTR_v5_2
private theorem hPK_v5_0 : pluckerChunk 231 64 64 23 295 64 31 cML_v5 rIL_v5 1008 40 319 0 0 = (889301, 60487761) := by decide +kernel
private theorem hPK_v5_1 : pluckerChunk 231 64 64 23 295 64 31 cML_v5 rIL_v5 1008 40 279 889301 60487761 = (5103243, 379239323) := by decide +kernel
private theorem hPK_v5_2 : pluckerChunk 231 64 64 23 295 64 31 cML_v5 rIL_v5 1008 40 239 5103243 379239323 = (8790003, 776528363) := by decide +kernel
private theorem hPK_v5_3 : pluckerChunk 231 64 64 23 295 64 31 cML_v5 rIL_v5 1008 40 199 8790003 776528363 = (10863963, 1081686203) := by decide +kernel
private theorem hPK_v5_4 : pluckerChunk 231 64 64 23 295 64 31 cML_v5 rIL_v5 1008 40 159 10863963 1081686203 = (11399243, 1180029282) := by decide +kernel
private theorem hPK_v5_5 : pluckerChunk 231 64 64 23 295 64 31 cML_v5 rIL_v5 1008 40 119 11399243 1180029282 = (11399670, 1180124997) := by decide +kernel
private theorem hPK_v5_6 : pluckerChunk 231 64 64 23 295 64 31 cML_v5 rIL_v5 1008 40 79 11399670 1180124997 = (11399670, 1180124997) := by decide +kernel
private theorem hPK_v5_7 : pluckerChunk 231 64 64 23 295 64 31 cML_v5 rIL_v5 1008 40 39 11399670 1180124997 = (11399670, 1180124997) := by decide +kernel
private theorem hPK_v5_8 : pluckerChunk 231 64 64 23 295 64 31 cML_v5 rIL_v5 1008 39 0 11399670 1180124997 = (11399670, 1180124997) := by decide +kernel
private theorem hPK_v5 : pluckerUGFast 231 64 64 23 295 64 = (11399670, 1180124997) := by
  apply pluckerUGFast_of_chunk hMF_v5 hsB_v5 hML_v5 hRL_v5
  rw [show 64 + 295 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_0]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_1]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_2]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_3]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_4]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_5]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_6]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_7]
  exact hPK_v5_8

theorem checked5_3001 : proved 3001 3322 device5 := by
  change skewCheck 3001 3322 25000000 23 ⟨168, 231, 64, 64, 23, 64, 795⟩ = true
  exact skewCheck_of_vals hTS_v5 hTR_v5 hPK_z5 hPK_v5 (by decide +kernel)

def device10 : Device := ⟨⟨103, 141, 42, 42, 19, 42, 341⟩, 319, 3⟩

private def cML_z10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 309, 327, 344, 360, 375, 389, 402, 414, 425, 435, 444, 452, 459, 465, 470, 474, 477, 479]
private def rIL_z10 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466]
private theorem hMF_z10 : cFastB 42 42 19 183 42 42 = 480 := by decide +kernel
private theorem hsB_z10 : Nat.sqrt 480 = 21 := by decide +kernel
private theorem hML_z10 : buildCMid 42 42 19 183 (nmin (141 + 1) 42) 0 = cML_z10 := by decide +kernel
private theorem hRL_z10 : buildRInf 3 480 200 1 = rIL_z10 := by decide +kernel
private theorem hPK_z10_0 : pluckerChunk 141 42 42 19 183 3 21 cML_z10 rIL_z10 480 40 185 0 0 = (716751, 5037219) := by decide +kernel
private theorem hPK_z10_1 : pluckerChunk 141 42 42 19 183 3 21 cML_z10 rIL_z10 480 40 145 716751 5037219 = (2624040, 44202636) := by decide +kernel
private theorem hPK_z10_2 : pluckerChunk 141 42 42 19 183 3 21 cML_z10 rIL_z10 480 40 105 2624040 44202636 = (3808000, 111786676) := by decide +kernel
private theorem hPK_z10_3 : pluckerChunk 141 42 42 19 183 3 21 cML_z10 rIL_z10 480 40 65 3808000 111786676 = (4233756, 151578906) := by decide +kernel
private theorem hPK_z10_4 : pluckerChunk 141 42 42 19 183 3 21 cML_z10 rIL_z10 480 40 25 4233756 151578906 = (4246720, 153185984) := by decide +kernel
private theorem hPK_z10_5 : pluckerChunk 141 42 42 19 183 3 21 cML_z10 rIL_z10 480 25 0 4246720 153185984 = (4246720, 153185984) := by decide +kernel
private theorem hPK_z10 : pluckerUGFast 141 42 42 19 183 3 = (4246720, 153185984) := by
  apply pluckerUGFast_of_chunk hMF_z10 hsB_z10 hML_z10 hRL_z10
  rw [show 42 + 183 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_0]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_1]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_2]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_3]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_4]
  exact hPK_z10_5
private def cML_v10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 309, 327, 344, 360, 375, 389, 402, 414, 425, 435, 444, 452, 459, 465, 470, 474, 477, 479]
private def rIL_v10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469]
private theorem hMF_v10 : cFastB 42 42 19 183 42 42 = 480 := by decide +kernel
private theorem hsB_v10 : Nat.sqrt 480 = 21 := by decide +kernel
private theorem hML_v10 : buildCMid 42 42 19 183 (nmin (141 + 1) 42) 0 = cML_v10 := by decide +kernel
private theorem hRL_v10 : buildRInf 42 480 200 1 = rIL_v10 := by decide +kernel
private theorem hTS_v10 : triStatsFast 141 42 42 19 = (58080, 4685000, 1571550) := by decide +kernel
private theorem hTR_v10_0 : triRankChunk 103 42 42 19 80 62 0 = 509810 := by decide +kernel
private theorem hTR_v10_1 : triRankChunk 103 42 42 19 62 0 509810 = 1749450 := by decide +kernel
private theorem hTR_v10 : triRankFastB 103 141 42 42 19 = 1749450 := by
  apply triRankFastB_of_chunk
  rw [show 141 + 1 = 80 + 62 by decide, triRankChunk_add, Nat.zero_add, hTR_v10_0]
  exact hTR_v10_1
private theorem hPK_v10_0 : pluckerChunk 141 42 42 19 183 42 21 cML_v10 rIL_v10 480 40 185 0 0 = (484701, 22322487) := by decide +kernel
private theorem hPK_v10_1 : pluckerChunk 141 42 42 19 183 42 21 cML_v10 rIL_v10 480 40 145 484701 22322487 = (1552517, 89905886) := by decide +kernel
private theorem hPK_v10_2 : pluckerChunk 141 42 42 19 183 42 21 cML_v10 rIL_v10 480 40 105 1552517 89905886 = (1869192, 121211610) := by decide +kernel
private theorem hPK_v10_3 : pluckerChunk 141 42 42 19 183 42 21 cML_v10 rIL_v10 480 40 65 1869192 121211610 = (1869663, 121274801) := by decide +kernel
private theorem hPK_v10_4 : pluckerChunk 141 42 42 19 183 42 21 cML_v10 rIL_v10 480 40 25 1869663 121274801 = (1869663, 121274801) := by decide +kernel
private theorem hPK_v10_5 : pluckerChunk 141 42 42 19 183 42 21 cML_v10 rIL_v10 480 25 0 1869663 121274801 = (1869663, 121274801) := by decide +kernel
private theorem hPK_v10 : pluckerUGFast 141 42 42 19 183 42 = (1869663, 121274801) := by
  apply pluckerUGFast_of_chunk hMF_v10 hsB_v10 hML_v10 hRL_v10
  rw [show 42 + 183 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_0]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_1]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_2]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_3]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_4]
  exact hPK_v10_5

theorem checked10_2601 : proved 2601 2900 device10 := by
  change skewCheck 2601 2900 319 3 ⟨103, 141, 42, 42, 19, 42, 341⟩ = true
  exact skewCheck_of_vals hTS_v10 hTR_v10 hPK_z10 hPK_v10 (by decide +kernel)

def device15 : Device := ⟨⟨59, 81, 23, 23, 8, 4, 128⟩, 25000, 8⟩

private def cML_z15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_z15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132]
private theorem hMF_z15 : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem hsB_z15 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem hML_z15 : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_z15 := by decide +kernel
private theorem hRL_z15 : buildRInf 8 144 200 1 = rIL_z15 := by decide +kernel
private theorem hPK_z15_0 : pluckerChunk 81 23 23 8 104 8 12 cML_z15 rIL_z15 144 40 87 0 0 = (200489, 3212240) := by decide +kernel
private theorem hPK_z15_1 : pluckerChunk 81 23 23 8 104 8 12 cML_z15 rIL_z15 144 40 47 200489 3212240 = (329919, 8710802) := by decide +kernel
private theorem hPK_z15_2 : pluckerChunk 81 23 23 8 104 8 12 cML_z15 rIL_z15 144 40 7 329919 8710802 = (331071, 8794292) := by decide +kernel
private theorem hPK_z15_3 : pluckerChunk 81 23 23 8 104 8 12 cML_z15 rIL_z15 144 7 0 331071 8794292 = (331071, 8794292) := by decide +kernel
private theorem hPK_z15 : pluckerUGFast 81 23 23 8 104 8 = (331071, 8794292) := by
  apply pluckerUGFast_of_chunk hMF_z15 hsB_z15 hML_z15 hRL_z15
  rw [show 23 + 104 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_z15_0]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_z15_1]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_z15_2]
  exact hPK_z15_3
private def cML_v15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_v15 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139]
private theorem hMF_v15 : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem hsB_v15 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem hML_v15 : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_v15 := by decide +kernel
private theorem hRL_v15 : buildRInf 4 144 200 1 = rIL_v15 := by decide +kernel
private theorem hTS_v15 : triStatsFast 81 23 23 8 = (10152, 467520, 144876) := by decide +kernel
private theorem hTR_v15_0 : triRankChunk 59 23 23 8 80 2 0 = 177067 := by decide +kernel
private theorem hTR_v15_1 : triRankChunk 59 23 23 8 2 0 177067 = 177300 := by decide +kernel
private theorem hTR_v15 : triRankFastB 59 81 23 23 8 = 177300 := by
  apply triRankFastB_of_chunk
  rw [show 81 + 1 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_v15_0]
  exact hTR_v15_1
private theorem hPK_v15_0 : pluckerChunk 81 23 23 8 104 4 12 cML_v15 rIL_v15 144 40 87 0 0 = (217402, 2503771) := by decide +kernel
private theorem hPK_v15_1 : pluckerChunk 81 23 23 8 104 4 12 cML_v15 rIL_v15 144 40 47 217402 2503771 = (377047, 8590785) := by decide +kernel
private theorem hPK_v15_2 : pluckerChunk 81 23 23 8 104 4 12 cML_v15 rIL_v15 144 40 7 377047 8590785 = (382703, 8971920) := by decide +kernel
private theorem hPK_v15_3 : pluckerChunk 81 23 23 8 104 4 12 cML_v15 rIL_v15 144 7 0 382703 8971920 = (382703, 8971920) := by decide +kernel
private theorem hPK_v15 : pluckerUGFast 81 23 23 8 104 4 = (382703, 8971920) := by
  apply pluckerUGFast_of_chunk hMF_v15 hsB_v15 hML_v15 hRL_v15
  rw [show 23 + 104 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_v15_0]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_v15_1]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_v15_2]
  exact hPK_v15_3

theorem checked15_2901 : proved 2901 3322 device15 := by
  change skewCheck 2901 3322 25000 8 ⟨59, 81, 23, 23, 8, 4, 128⟩ = true
  exact skewCheck_of_vals hTS_v15 hTR_v15 hPK_z15 hPK_v15 (by decide +kernel)

def device20 : Device := ⟨⟨38, 52, 15, 15, 6, 1, 80⟩, 79, 0⟩

private def cML_z20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_z20 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem hMF_z20 : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem hsB_z20 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_z20 : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_z20 := by decide +kernel
private theorem hRL_z20 : buildRInf 0 70 200 1 = rIL_z20 := by decide +kernel
private theorem hPK_z20_0 : pluckerChunk 52 15 15 6 67 0 8 cML_z20 rIL_z20 70 40 42 0 0 = (76521, 645833) := by decide +kernel
private theorem hPK_z20_1 : pluckerChunk 52 15 15 6 67 0 8 cML_z20 rIL_z20 70 40 2 76521 645833 = (94281, 1196578) := by decide +kernel
private theorem hPK_z20_2 : pluckerChunk 52 15 15 6 67 0 8 cML_z20 rIL_z20 70 2 0 94281 1196578 = (94281, 1196578) := by decide +kernel
private theorem hPK_z20 : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := by
  apply pluckerUGFast_of_chunk hMF_z20 hsB_z20 hML_z20 hRL_z20
  rw [show 15 + 67 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_z20_0]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_z20_1]
  exact hPK_z20_2
private def cML_v20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_v20 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_v20 : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem hsB_v20 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_v20 : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_v20 := by decide +kernel
private theorem hRL_v20 : buildRInf 1 70 200 1 = rIL_v20 := by decide +kernel
private theorem hTS_v20 : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := by decide +kernel
private theorem hTR_v20_0 : triRankChunk 38 15 15 6 53 0 0 = 36134 := by decide +kernel
private theorem hTR_v20 : triRankFastB 38 52 15 15 6 = 36134 := by
  apply triRankFastB_of_chunk
  exact hTR_v20_0
private theorem hPK_v20_0 : pluckerChunk 52 15 15 6 67 1 8 cML_v20 rIL_v20 70 40 42 0 0 = (72541, 728160) := by decide +kernel
private theorem hPK_v20_1 : pluckerChunk 52 15 15 6 67 1 8 cML_v20 rIL_v20 70 40 2 72541 728160 = (86716, 1191345) := by decide +kernel
private theorem hPK_v20_2 : pluckerChunk 52 15 15 6 67 1 8 cML_v20 rIL_v20 70 2 0 86716 1191345 = (86716, 1191345) := by decide +kernel
private theorem hPK_v20 : pluckerUGFast 52 15 15 6 67 1 = (86716, 1191345) := by
  apply pluckerUGFast_of_chunk hMF_v20 hsB_v20 hML_v20 hRL_v20
  rw [show 15 + 67 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_v20_0]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_v20_1]
  exact hPK_v20_2

theorem checked20_2901 : proved 2901 3322 device20 := by
  change skewCheck 2901 3322 79 0 ⟨38, 52, 15, 15, 6, 1, 80⟩ = true
  exact skewCheck_of_vals hTS_v20 hTR_v20 hPK_z20 hPK_v20 (by decide +kernel)


theorem checked20_3001 : proved 3001 3322 device20 := by
  change skewCheck 3001 3322 79 0 ⟨38, 52, 15, 15, 6, 1, 80⟩ = true
  exact skewCheck_of_vals hTS_v20 hTR_v20 hPK_z20 hPK_v20 (by decide +kernel)


end Koala7039.Projection
