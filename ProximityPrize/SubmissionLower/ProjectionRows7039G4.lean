import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
namespace Koala7039.Projection
open Koala7000.MiddleBanks
def device4 : Device := ⟨⟨168, 231, 64, 64, 23, 64, 835⟩, 25000000, 23⟩

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 684, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005, 1007]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853, 894, 936, 978]
private theorem hMF_z4 : cFastB 64 64 23 295 64 64 = 1008 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 1008 = 31 := by decide +kernel
private theorem hML_z4 : buildCMid 64 64 23 295 (nmin (231 + 1) 64) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 23 1008 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 231 64 64 23 295 23 31 cML_z4 rIL_z4 1008 40 319 0 0 = (1133251, 30606469) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 231 64 64 23 295 23 31 cML_z4 rIL_z4 1008 40 279 1133251 30606469 = (6711480, 222971217) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 231 64 64 23 295 23 31 cML_z4 rIL_z4 1008 40 239 6711480 222971217 = (12070000, 579394017) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 231 64 64 23 295 23 31 cML_z4 rIL_z4 1008 40 199 12070000 579394017 = (15815720, 977426417) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 231 64 64 23 295 23 31 cML_z4 rIL_z4 1008 40 159 15815720 977426417 = (17948640, 1288044417) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 231 64 64 23 295 23 31 cML_z4 rIL_z4 1008 40 119 17948640 1288044417 = (18534086, 1394832780) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 231 64 64 23 295 23 31 cML_z4 rIL_z4 1008 40 79 18534086 1394832780 = (18536175, 1395293156) := by decide +kernel
private theorem hPK_z4_7 : pluckerChunk 231 64 64 23 295 23 31 cML_z4 rIL_z4 1008 40 39 18536175 1395293156 = (18536175, 1395293156) := by decide +kernel
private theorem hPK_z4_8 : pluckerChunk 231 64 64 23 295 23 31 cML_z4 rIL_z4 1008 39 0 18536175 1395293156 = (18536175, 1395293156) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 231 64 64 23 295 23 = (18536175, 1395293156) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 64 + 295 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_6]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_7]
  exact hPK_z4_8
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 684, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005, 1007]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem hMF_v4 : cFastB 64 64 23 295 64 64 = 1008 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 1008 = 31 := by decide +kernel
private theorem hML_v4 : buildCMid 64 64 23 295 (nmin (231 + 1) 64) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 64 1008 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 231 64 64 23 = (201600, 26412204, 8113208) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 168 64 64 23 80 152 0 = 520076 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 168 64 64 23 80 72 520076 = 5155032 := by decide +kernel
private theorem hTR_v4_2 : triRankChunk 168 64 64 23 72 0 5155032 = 9950508 := by decide +kernel
private theorem hTR_v4 : triRankFastB 168 231 64 64 23 = 9950508 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 80 + 152 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  rw [show 152 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_1]
  exact hTR_v4_2
private theorem hPK_v4_0 : pluckerChunk 231 64 64 23 295 64 31 cML_v4 rIL_v4 1008 40 319 0 0 = (889301, 60487761) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 231 64 64 23 295 64 31 cML_v4 rIL_v4 1008 40 279 889301 60487761 = (5103243, 379239323) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 231 64 64 23 295 64 31 cML_v4 rIL_v4 1008 40 239 5103243 379239323 = (8790003, 776528363) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 231 64 64 23 295 64 31 cML_v4 rIL_v4 1008 40 199 8790003 776528363 = (10863963, 1081686203) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 231 64 64 23 295 64 31 cML_v4 rIL_v4 1008 40 159 10863963 1081686203 = (11399243, 1180029282) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 231 64 64 23 295 64 31 cML_v4 rIL_v4 1008 40 119 11399243 1180029282 = (11399670, 1180124997) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 231 64 64 23 295 64 31 cML_v4 rIL_v4 1008 40 79 11399670 1180124997 = (11399670, 1180124997) := by decide +kernel
private theorem hPK_v4_7 : pluckerChunk 231 64 64 23 295 64 31 cML_v4 rIL_v4 1008 40 39 11399670 1180124997 = (11399670, 1180124997) := by decide +kernel
private theorem hPK_v4_8 : pluckerChunk 231 64 64 23 295 64 31 cML_v4 rIL_v4 1008 39 0 11399670 1180124997 = (11399670, 1180124997) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 231 64 64 23 295 64 = (11399670, 1180124997) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 64 + 295 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_6]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_7]
  exact hPK_v4_8

theorem checked4_2901 : proved 2901 3322 device4 := by
  change skewCheck 2901 3322 25000000 23 ⟨168, 231, 64, 64, 23, 64, 835⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

def device9 : Device := ⟨⟨109, 149, 45, 45, 17, 17, 146⟩, 8500000, 17⟩

private def cML_z9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 386, 402, 417, 431, 444, 456, 467, 477, 486, 494, 501, 507, 512, 516, 519, 521]
private def rIL_z9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502]
private theorem hMF_z9 : cFastB 45 45 17 194 45 45 = 522 := by decide +kernel
private theorem hsB_z9 : Nat.sqrt 522 = 22 := by decide +kernel
private theorem hML_z9 : buildCMid 45 45 17 194 (nmin (149 + 1) 45) 0 = cML_z9 := by decide +kernel
private theorem hRL_z9 : buildRInf 17 522 200 1 = rIL_z9 := by decide +kernel
private theorem hPK_z9_0 : pluckerChunk 149 45 45 17 194 17 22 cML_z9 rIL_z9 522 40 199 0 0 = (679502, 14304069) := by decide +kernel
private theorem hPK_z9_1 : pluckerChunk 149 45 45 17 194 17 22 cML_z9 rIL_z9 522 40 159 679502 14304069 = (2523578, 82749721) := by decide +kernel
private theorem hPK_z9_2 : pluckerChunk 149 45 45 17 194 17 22 cML_z9 rIL_z9 522 40 119 2523578 82749721 = (3564498, 161358381) := by decide +kernel
private theorem hPK_z9_3 : pluckerChunk 149 45 45 17 194 17 22 cML_z9 rIL_z9 522 40 79 3564498 161358381 = (3808139, 188192659) := by decide +kernel
private theorem hPK_z9_4 : pluckerChunk 149 45 45 17 194 17 22 cML_z9 rIL_z9 522 40 39 3808139 188192659 = (3808139, 188192659) := by decide +kernel
private theorem hPK_z9_5 : pluckerChunk 149 45 45 17 194 17 22 cML_z9 rIL_z9 522 39 0 3808139 188192659 = (3808139, 188192659) := by decide +kernel
private theorem hPK_z9 : pluckerUGFast 149 45 45 17 194 17 = (3808139, 188192659) := by
  apply pluckerUGFast_of_chunk hMF_z9 hsB_z9 hML_z9 hRL_z9
  rw [show 45 + 194 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_0]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_1]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_2]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_3]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_4]
  exact hPK_z9_5
private def cML_v9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 386, 402, 417, 431, 444, 456, 467, 477, 486, 494, 501, 507, 512, 516, 519, 521]
private def rIL_v9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502]
private theorem hMF_v9 : cFastB 45 45 17 194 45 45 = 522 := by decide +kernel
private theorem hsB_v9 : Nat.sqrt 522 = 22 := by decide +kernel
private theorem hML_v9 : buildCMid 45 45 17 194 (nmin (149 + 1) 45) 0 = cML_v9 := by decide +kernel
private theorem hRL_v9 : buildRInf 17 522 200 1 = rIL_v9 := by decide +kernel
private theorem hTS_v9 : triStatsFast 149 45 45 17 = (66555, 5681796, 1889067) := by decide +kernel
private theorem hTR_v9_0 : triRankChunk 109 45 45 17 80 70 0 = 527661 := by decide +kernel
private theorem hTR_v9_1 : triRankChunk 109 45 45 17 70 0 527661 = 2121279 := by decide +kernel
private theorem hTR_v9 : triRankFastB 109 149 45 45 17 = 2121279 := by
  apply triRankFastB_of_chunk
  rw [show 149 + 1 = 80 + 70 by decide, triRankChunk_add, Nat.zero_add, hTR_v9_0]
  exact hTR_v9_1
private theorem hPK_v9_0 : pluckerChunk 149 45 45 17 194 17 22 cML_v9 rIL_v9 522 40 199 0 0 = (679502, 14304069) := by decide +kernel
private theorem hPK_v9_1 : pluckerChunk 149 45 45 17 194 17 22 cML_v9 rIL_v9 522 40 159 679502 14304069 = (2523578, 82749721) := by decide +kernel
private theorem hPK_v9_2 : pluckerChunk 149 45 45 17 194 17 22 cML_v9 rIL_v9 522 40 119 2523578 82749721 = (3564498, 161358381) := by decide +kernel
private theorem hPK_v9_3 : pluckerChunk 149 45 45 17 194 17 22 cML_v9 rIL_v9 522 40 79 3564498 161358381 = (3808139, 188192659) := by decide +kernel
private theorem hPK_v9_4 : pluckerChunk 149 45 45 17 194 17 22 cML_v9 rIL_v9 522 40 39 3808139 188192659 = (3808139, 188192659) := by decide +kernel
private theorem hPK_v9_5 : pluckerChunk 149 45 45 17 194 17 22 cML_v9 rIL_v9 522 39 0 3808139 188192659 = (3808139, 188192659) := by decide +kernel
private theorem hPK_v9 : pluckerUGFast 149 45 45 17 194 17 = (3808139, 188192659) := by
  apply pluckerUGFast_of_chunk hMF_v9 hsB_v9 hML_v9 hRL_v9
  rw [show 45 + 194 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_0]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_1]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_2]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_3]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_4]
  exact hPK_v9_5

theorem checked9_2901 : proved 2901 3322 device9 := by
  change skewCheck 2901 3322 8500000 17 ⟨109, 149, 45, 45, 17, 17, 146⟩ = true
  exact skewCheck_of_vals hTS_v9 hTR_v9 hPK_z9 hPK_v9 (by decide +kernel)

def device14 : Device := ⟨⟨63, 86, 25, 25, 9, 4, 134⟩, 25000, 9⟩

private def cML_z14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_z14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154]
private theorem hMF_z14 : cFastB 25 25 9 111 25 25 = 170 := by decide +kernel
private theorem hsB_z14 : Nat.sqrt 170 = 13 := by decide +kernel
private theorem hML_z14 : buildCMid 25 25 9 111 (nmin (86 + 1) 25) 0 = cML_z14 := by decide +kernel
private theorem hRL_z14 : buildRInf 9 170 200 1 = rIL_z14 := by decide +kernel
private theorem hPK_z14_0 : pluckerChunk 86 25 25 9 111 9 13 cML_z14 rIL_z14 170 40 96 0 0 = (240576, 3935337) := by decide +kernel
private theorem hPK_z14_1 : pluckerChunk 86 25 25 9 111 9 13 cML_z14 rIL_z14 170 40 56 240576 3935337 = (425701, 11841956) := by decide +kernel
private theorem hPK_z14_2 : pluckerChunk 86 25 25 9 111 9 13 cML_z14 rIL_z14 170 40 16 425701 11841956 = (431321, 12248949) := by decide +kernel
private theorem hPK_z14_3 : pluckerChunk 86 25 25 9 111 9 13 cML_z14 rIL_z14 170 16 0 431321 12248949 = (431321, 12248949) := by decide +kernel
private theorem hPK_z14 : pluckerUGFast 86 25 25 9 111 9 = (431321, 12248949) := by
  apply pluckerUGFast_of_chunk hMF_z14 hsB_z14 hML_z14 hRL_z14
  rw [show 25 + 111 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_z14_0]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_z14_1]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_z14_2]
  exact hPK_z14_3
private def cML_v14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_v14 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem hMF_v14 : cFastB 25 25 9 111 25 25 = 170 := by decide +kernel
private theorem hsB_v14 : Nat.sqrt 170 = 13 := by decide +kernel
private theorem hML_v14 : buildCMid 25 25 9 111 (nmin (86 + 1) 25) 0 = cML_v14 := by decide +kernel
private theorem hRL_v14 : buildRInf 4 170 200 1 = rIL_v14 := by decide +kernel
private theorem hTS_v14 : triStatsFast 86 25 25 9 = (12665, 621010, 197530) := by decide +kernel
private theorem hTR_v14_0 : triRankChunk 63 25 25 9 80 7 0 = 231835 := by decide +kernel
private theorem hTR_v14_1 : triRankChunk 63 25 25 9 7 0 231835 = 236749 := by decide +kernel
private theorem hTR_v14 : triRankFastB 63 86 25 25 9 = 236749 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_v14_0]
  exact hTR_v14_1
private theorem hPK_v14_0 : pluckerChunk 86 25 25 9 111 4 13 cML_v14 rIL_v14 170 40 96 0 0 = (263832, 2843460) := by decide +kernel
private theorem hPK_v14_1 : pluckerChunk 86 25 25 9 111 4 13 cML_v14 rIL_v14 170 40 56 263832 2843460 = (494232, 11323360) := by decide +kernel
private theorem hPK_v14_2 : pluckerChunk 86 25 25 9 111 4 13 cML_v14 rIL_v14 170 40 16 494232 11323360 = (512632, 12551870) := by decide +kernel
private theorem hPK_v14_3 : pluckerChunk 86 25 25 9 111 4 13 cML_v14 rIL_v14 170 16 0 512632 12551870 = (512632, 12551870) := by decide +kernel
private theorem hPK_v14 : pluckerUGFast 86 25 25 9 111 4 = (512632, 12551870) := by
  apply pluckerUGFast_of_chunk hMF_v14 hsB_v14 hML_v14 hRL_v14
  rw [show 25 + 111 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_v14_0]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_v14_1]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_v14_2]
  exact hPK_v14_3

theorem checked14_2601 : proved 2601 2900 device14 := by
  change skewCheck 2601 2900 25000 9 ⟨63, 86, 25, 25, 9, 4, 134⟩ = true
  exact skewCheck_of_vals hTS_v14 hTR_v14 hPK_z14 hPK_v14 (by decide +kernel)

def device19 : Device := ⟨⟨41, 56, 17, 17, 8, 1, 80⟩, 79, 0⟩

private def cML_z19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 62, 69, 75, 80, 84, 87, 89]
private def rIL_z19 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem hMF_z19 : cFastB 17 17 8 73 17 17 = 90 := by decide +kernel
private theorem hsB_z19 : Nat.sqrt 90 = 9 := by decide +kernel
private theorem hML_z19 : buildCMid 17 17 8 73 (nmin (56 + 1) 17) 0 = cML_z19 := by decide +kernel
private theorem hRL_z19 : buildRInf 0 90 200 1 = rIL_z19 := by decide +kernel
private theorem hPK_z19_0 : pluckerChunk 56 17 17 8 73 0 9 cML_z19 rIL_z19 90 40 50 0 0 = (104775, 804562) := by decide +kernel
private theorem hPK_z19_1 : pluckerChunk 56 17 17 8 73 0 9 cML_z19 rIL_z19 90 40 10 104775 804562 = (140100, 1876333) := by decide +kernel
private theorem hPK_z19_2 : pluckerChunk 56 17 17 8 73 0 9 cML_z19 rIL_z19 90 10 0 140100 1876333 = (140100, 1876333) := by decide +kernel
private theorem hPK_z19 : pluckerUGFast 56 17 17 8 73 0 = (140100, 1876333) := by
  apply pluckerUGFast_of_chunk hMF_z19 hsB_z19 hML_z19 hRL_z19
  rw [show 17 + 73 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_z19_0]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_z19_1]
  exact hPK_z19_2
private def cML_v19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 62, 69, 75, 80, 84, 87, 89]
private def rIL_v19 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem hMF_v19 : cFastB 17 17 8 73 17 17 = 90 := by decide +kernel
private theorem hsB_v19 : Nat.sqrt 90 = 9 := by decide +kernel
private theorem hML_v19 : buildCMid 17 17 8 73 (nmin (56 + 1) 17) 0 = cML_v19 := by decide +kernel
private theorem hRL_v19 : buildRInf 1 90 200 1 = rIL_v19 := by decide +kernel
private theorem hTS_v19 : triStatsFast 56 17 17 8 = (4365, 140100, 47400) := by decide +kernel
private theorem hTR_v19_0 : triRankChunk 41 17 17 8 57 0 0 = 53009 := by decide +kernel
private theorem hTR_v19 : triRankFastB 41 56 17 17 8 = 53009 := by
  apply triRankFastB_of_chunk
  exact hTR_v19_0
private theorem hPK_v19_0 : pluckerChunk 56 17 17 8 73 1 9 cML_v19 rIL_v19 90 40 50 0 0 = (100071, 927539) := by decide +kernel
private theorem hPK_v19_1 : pluckerChunk 56 17 17 8 73 1 9 cML_v19 rIL_v19 90 40 10 100071 927539 = (129503, 1869911) := by decide +kernel
private theorem hPK_v19_2 : pluckerChunk 56 17 17 8 73 1 9 cML_v19 rIL_v19 90 10 0 129503 1869911 = (129503, 1869911) := by decide +kernel
private theorem hPK_v19 : pluckerUGFast 56 17 17 8 73 1 = (129503, 1869911) := by
  apply pluckerUGFast_of_chunk hMF_v19 hsB_v19 hML_v19 hRL_v19
  rw [show 17 + 73 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_v19_0]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_v19_1]
  exact hPK_v19_2

theorem checked19_2601 : proved 2601 2900 device19 := by
  change skewCheck 2601 2900 79 0 ⟨41, 56, 17, 17, 8, 1, 80⟩ = true
  exact skewCheck_of_vals hTS_v19 hTR_v19 hPK_z19 hPK_v19 (by decide +kernel)


end Koala7039.Projection
