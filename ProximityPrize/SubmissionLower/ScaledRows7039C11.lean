import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet11 : Device := ⟨⟨151, 205, 66, 66, 27, 66, 276⟩, 419, 5⟩

private def cML_z11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 686, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117, 1119]
private def rIL_z11 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111]
private theorem hMF_z11 : cFastB 66 66 27 271 66 66 = 1120 := by decide +kernel
private theorem hsB_z11 : Nat.sqrt 1120 = 33 := by decide +kernel
private theorem hML_z11 : buildCMid 66 66 27 271 (nmin (205 + 1) 66) 0 = cML_z11 := by decide +kernel
private theorem hRL_z11 : buildRInf 5 1120 200 1 = rIL_z11 := by decide +kernel
private theorem hPK_z11_0 : pluckerChunk 205 66 66 27 271 5 33 cML_z11 rIL_z11 1120 40 297 0 0 = (1085651, 9780839) := by decide +kernel
private theorem hPK_z11_1 : pluckerChunk 205 66 66 27 271 5 33 cML_z11 rIL_z11 1120 40 257 1085651 9780839 = (6790940, 91679303) := by decide +kernel
private theorem hPK_z11_2 : pluckerChunk 205 66 66 27 271 5 33 cML_z11 rIL_z11 1120 40 217 6790940 91679303 = (12830533, 317786973) := by decide +kernel
private theorem hPK_z11_3 : pluckerChunk 205 66 66 27 271 5 33 cML_z11 rIL_z11 1120 40 177 12830533 317786973 = (17130333, 642655573) := by decide +kernel
private theorem hPK_z11_4 : pluckerChunk 205 66 66 27 271 5 33 cML_z11 rIL_z11 1120 40 137 17130333 642655573 = (19638133, 929812173) := by decide +kernel
private theorem hPK_z11_5 : pluckerChunk 205 66 66 27 271 5 33 cML_z11 rIL_z11 1120 40 97 19638133 929812173 = (20455028, 1053130166) := by decide +kernel
private theorem hPK_z11_6 : pluckerChunk 205 66 66 27 271 5 33 cML_z11 rIL_z11 1120 40 57 20455028 1053130166 = (20482433, 1058170404) := by decide +kernel
private theorem hPK_z11_7 : pluckerChunk 205 66 66 27 271 5 33 cML_z11 rIL_z11 1120 40 17 20482433 1058170404 = (20482433, 1058170404) := by decide +kernel
private theorem hPK_z11_8 : pluckerChunk 205 66 66 27 271 5 33 cML_z11 rIL_z11 1120 17 0 20482433 1058170404 = (20482433, 1058170404) := by decide +kernel
private theorem hPK_z11 : pluckerUGFast 205 66 66 27 271 5 = (20482433, 1058170404) := by
  apply pluckerUGFast_of_chunk hMF_z11 hsB_z11 hML_z11 hRL_z11
  rw [show 66 + 271 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_z11_0]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_z11_1]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_z11_2]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_z11_3]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_z11_4]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_z11_5]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_z11_6]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_z11_7]
  exact hPK_z11_8
private def cML_v11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 686, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117, 1119]
private def rIL_v11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem hMF_v11 : cFastB 66 66 27 271 66 66 = 1120 := by decide +kernel
private theorem hsB_v11 : Nat.sqrt 1120 = 33 := by decide +kernel
private theorem hML_v11 : buildCMid 66 66 27 271 (nmin (205 + 1) 66) 0 = cML_v11 := by decide +kernel
private theorem hRL_v11 : buildRInf 66 1120 200 1 = rIL_v11 := by decide +kernel
private theorem hTS_v11 : triStatsFast 205 66 66 27 = (193760, 22946280, 8155378) := by decide +kernel
private theorem hTR_v11_0 : triRankChunk 151 66 66 27 80 126 0 = 858497 := by decide +kernel
private theorem hTR_v11_1 : triRankChunk 151 66 66 27 80 46 858497 = 6617614 := by decide +kernel
private theorem hTR_v11_2 : triRankChunk 151 66 66 27 46 0 6617614 = 8513879 := by decide +kernel
private theorem hTR_v11 : triRankFastB 151 205 66 66 27 = 8513879 := by
  apply triRankFastB_of_chunk
  rw [show 205 + 1 = 80 + 126 by decide, triRankChunk_add, Nat.zero_add, hTR_v11_0]
  rw [show 126 = 80 + 46 by decide, triRankChunk_add, Nat.zero_add, hTR_v11_1]
  exact hTR_v11_2
private theorem hPK_v11_0 : pluckerChunk 205 66 66 27 271 66 33 cML_v11 rIL_v11 1120 40 297 0 0 = (722701, 50608871) := by decide +kernel
private theorem hPK_v11_1 : pluckerChunk 205 66 66 27 271 66 33 cML_v11 rIL_v11 1120 40 257 722701 50608871 = (4231220, 319568752) := by decide +kernel
private theorem hPK_v11_2 : pluckerChunk 205 66 66 27 271 66 33 cML_v11 rIL_v11 1120 40 217 4231220 319568752 = (7132460, 630209552) := by decide +kernel
private theorem hPK_v11_3 : pluckerChunk 205 66 66 27 271 66 33 cML_v11 rIL_v11 1120 40 177 7132460 630209552 = (8253855, 793108247) := by decide +kernel
private theorem hPK_v11_4 : pluckerChunk 205 66 66 27 271 66 33 cML_v11 rIL_v11 1120 40 137 8253855 793108247 = (8300808, 801575724) := by decide +kernel
private theorem hPK_v11_5 : pluckerChunk 205 66 66 27 271 66 33 cML_v11 rIL_v11 1120 40 97 8300808 801575724 = (8300808, 801575724) := by decide +kernel
private theorem hPK_v11_6 : pluckerChunk 205 66 66 27 271 66 33 cML_v11 rIL_v11 1120 40 57 8300808 801575724 = (8300808, 801575724) := by decide +kernel
private theorem hPK_v11_7 : pluckerChunk 205 66 66 27 271 66 33 cML_v11 rIL_v11 1120 40 17 8300808 801575724 = (8300808, 801575724) := by decide +kernel
private theorem hPK_v11_8 : pluckerChunk 205 66 66 27 271 66 33 cML_v11 rIL_v11 1120 17 0 8300808 801575724 = (8300808, 801575724) := by decide +kernel
private theorem hPK_v11 : pluckerUGFast 205 66 66 27 271 66 = (8300808, 801575724) := by
  apply pluckerUGFast_of_chunk hMF_v11 hsB_v11 hML_v11 hRL_v11
  rw [show 66 + 271 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_v11_0]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_v11_1]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_v11_2]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_v11_3]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_v11_4]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_v11_5]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_v11_6]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_v11_7]
  exact hPK_v11_8

theorem entry11_2031 : proved 2031 2600 sheet11 := by
  change skewCheck 2031 2600 419 5 ⟨151, 205, 66, 66, 27, 66, 276⟩ = true
  exact skewCheck_of_vals hTS_v11 hTR_v11 hPK_z11 hPK_v11 (by decide +kernel)

def sheet27 : Device := ⟨⟨114, 156, 47, 47, 20, 23, 143⟩, 25000, 15⟩

private def cML_z27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_z27 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570]
private theorem hMF_z27 : cFastB 47 47 20 203 47 47 = 588 := by decide +kernel
private theorem hsB_z27 : Nat.sqrt 588 = 24 := by decide +kernel
private theorem hML_z27 : buildCMid 47 47 20 203 (nmin (156 + 1) 47) 0 = cML_z27 := by decide +kernel
private theorem hRL_z27 : buildRInf 15 588 200 1 = rIL_z27 := by decide +kernel
private theorem hPK_z27_0 : pluckerChunk 156 47 47 20 203 15 24 cML_z27 rIL_z27 588 40 210 0 0 = (734601, 13976898) := by decide +kernel
private theorem hPK_z27_1 : pluckerChunk 156 47 47 20 203 15 24 cML_z27 rIL_z27 588 40 170 734601 13976898 = (3018022, 90092549) := by decide +kernel
private theorem hPK_z27_2 : pluckerChunk 156 47 47 20 203 15 24 cML_z27 rIL_z27 588 40 130 3018022 90092549 = (4438302, 191366229) := by decide +kernel
private theorem hPK_z27_3 : pluckerChunk 156 47 47 20 203 15 24 cML_z27 rIL_z27 588 40 90 4438302 191366229 = (4925922, 244046676) := by decide +kernel
private theorem hPK_z27_4 : pluckerChunk 156 47 47 20 203 15 24 cML_z27 rIL_z27 588 40 50 4925922 244046676 = (4933510, 245117465) := by decide +kernel
private theorem hPK_z27_5 : pluckerChunk 156 47 47 20 203 15 24 cML_z27 rIL_z27 588 40 10 4933510 245117465 = (4933510, 245117465) := by decide +kernel
private theorem hPK_z27_6 : pluckerChunk 156 47 47 20 203 15 24 cML_z27 rIL_z27 588 10 0 4933510 245117465 = (4933510, 245117465) := by decide +kernel
private theorem hPK_z27 : pluckerUGFast 156 47 47 20 203 15 = (4933510, 245117465) := by
  apply pluckerUGFast_of_chunk hMF_z27 hsB_z27 hML_z27 hRL_z27
  rw [show 47 + 203 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_z27_0]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_z27_1]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_z27_2]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_z27_3]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_z27_4]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_z27_5]
  exact hPK_z27_6
private def cML_v27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_v27 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578]
private theorem hMF_v27 : cFastB 47 47 20 203 47 47 = 588 := by decide +kernel
private theorem hsB_v27 : Nat.sqrt 588 = 24 := by decide +kernel
private theorem hML_v27 : buildCMid 47 47 20 203 (nmin (156 + 1) 47) 0 = cML_v27 := by decide +kernel
private theorem hRL_v27 : buildRInf 23 588 200 1 = rIL_v27 := by decide +kernel
private theorem hTS_v27 : triStatsFast 156 47 47 20 = (78498, 7015232, 2364166) := by decide +kernel
private theorem hTR_v27_0 : triRankChunk 114 47 47 20 80 77 0 = 559916 := by decide +kernel
private theorem hTR_v27_1 : triRankChunk 114 47 47 20 77 0 559916 = 2611287 := by decide +kernel
private theorem hTR_v27 : triRankFastB 114 156 47 47 20 = 2611287 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_v27_0]
  exact hTR_v27_1
private theorem hPK_v27_0 : pluckerChunk 156 47 47 20 203 23 24 cML_v27 rIL_v27 588 40 210 0 0 = (687001, 18569794) := by decide +kernel
private theorem hPK_v27_1 : pluckerChunk 156 47 47 20 203 23 24 cML_v27 rIL_v27 588 40 170 687001 18569794 = (2775220, 105749119) := by decide +kernel
private theorem hPK_v27_2 : pluckerChunk 156 47 47 20 203 23 24 cML_v27 rIL_v27 588 40 130 2775220 105749119 = (3990940, 202751239) := by decide +kernel
private theorem hPK_v27_3 : pluckerChunk 156 47 47 20 203 23 24 cML_v27 rIL_v27 588 40 90 3990940 202751239 = (4299070, 238155624) := by decide +kernel
private theorem hPK_v27_4 : pluckerChunk 156 47 47 20 203 23 24 cML_v27 rIL_v27 588 40 50 4299070 238155624 = (4299080, 238157169) := by decide +kernel
private theorem hPK_v27_5 : pluckerChunk 156 47 47 20 203 23 24 cML_v27 rIL_v27 588 40 10 4299080 238157169 = (4299080, 238157169) := by decide +kernel
private theorem hPK_v27_6 : pluckerChunk 156 47 47 20 203 23 24 cML_v27 rIL_v27 588 10 0 4299080 238157169 = (4299080, 238157169) := by decide +kernel
private theorem hPK_v27 : pluckerUGFast 156 47 47 20 203 23 = (4299080, 238157169) := by
  apply pluckerUGFast_of_chunk hMF_v27 hsB_v27 hML_v27 hRL_v27
  rw [show 47 + 203 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_v27_0]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_v27_1]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_v27_2]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_v27_3]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_v27_4]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_v27_5]
  exact hPK_v27_6

theorem entry27_3201 : proved 3201 3322 sheet27 := by
  change skewCheck 3201 3322 25000 15 ⟨114, 156, 47, 47, 20, 23, 143⟩ = true
  exact skewCheck_of_vals hTS_v27 hTR_v27 hPK_z27 hPK_v27 (by decide +kernel)

def sheet43 : Device := ⟨⟨87, 119, 32, 32, 11, 21, 448⟩, 25000, 10⟩

private def cML_z43 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_z43 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255]
private theorem hMF_z43 : cFastB 32 32 11 151 32 32 = 264 := by decide +kernel
private theorem hsB_z43 : Nat.sqrt 264 = 16 := by decide +kernel
private theorem hML_z43 : buildCMid 32 32 11 151 (nmin (119 + 1) 32) 0 = cML_z43 := by decide +kernel
private theorem hRL_z43 : buildRInf 10 264 200 1 = rIL_z43 := by decide +kernel
private theorem hPK_z43_0 : pluckerChunk 119 32 32 11 151 10 16 cML_z43 rIL_z43 264 40 143 0 0 = (471840, 7245340) := by decide +kernel
private theorem hPK_z43_1 : pluckerChunk 119 32 32 11 151 10 16 cML_z43 rIL_z43 264 40 103 471840 7245340 = (1126159, 33492046) := by decide +kernel
private theorem hPK_z43_2 : pluckerChunk 119 32 32 11 151 10 16 cML_z43 rIL_z43 264 40 63 1126159 33492046 = (1358994, 51345392) := by decide +kernel
private theorem hPK_z43_3 : pluckerChunk 119 32 32 11 151 10 16 cML_z43 rIL_z43 264 40 23 1358994 51345392 = (1361719, 51639594) := by decide +kernel
private theorem hPK_z43_4 : pluckerChunk 119 32 32 11 151 10 16 cML_z43 rIL_z43 264 23 0 1361719 51639594 = (1361719, 51639594) := by decide +kernel
private theorem hPK_z43 : pluckerUGFast 119 32 32 11 151 10 = (1361719, 51639594) := by
  apply pluckerUGFast_of_chunk hMF_z43 hsB_z43 hML_z43 hRL_z43
  rw [show 32 + 151 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_z43_0]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_z43_1]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_z43_2]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_z43_3]
  exact hPK_z43_4
private def cML_v43 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_v43 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243]
private theorem hMF_v43 : cFastB 32 32 11 151 32 32 = 264 := by decide +kernel
private theorem hsB_v43 : Nat.sqrt 264 = 16 := by decide +kernel
private theorem hML_v43 : buildCMid 32 32 11 151 (nmin (119 + 1) 32) 0 = cML_v43 := by decide +kernel
private theorem hRL_v43 : buildRInf 21 264 200 1 = rIL_v43 := by decide +kernel
private theorem hTS_v43 : triStatsFast 119 32 32 11 = (27456, 1846394, 546788) := by decide +kernel
private theorem hTR_v43_0 : triRankChunk 87 32 32 11 80 40 0 = 329912 := by decide +kernel
private theorem hTR_v43_1 : triRankChunk 87 32 32 11 40 0 329912 = 713790 := by decide +kernel
private theorem hTR_v43 : triRankFastB 87 119 32 32 11 = 713790 := by
  apply triRankFastB_of_chunk
  rw [show 119 + 1 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_v43_0]
  exact hTR_v43_1
private theorem hPK_v43_0 : pluckerChunk 119 32 32 11 151 21 16 cML_v43 rIL_v43 264 40 143 0 0 = (414369, 10962972) := by decide +kernel
private theorem hPK_v43_1 : pluckerChunk 119 32 32 11 151 21 16 cML_v43 rIL_v43 264 40 103 414369 10962972 = (947649, 38257732) := by decide +kernel
private theorem hPK_v43_2 : pluckerChunk 119 32 32 11 151 21 16 cML_v43 rIL_v43 264 40 63 947649 38257732 = (1073010, 48923485) := by decide +kernel
private theorem hPK_v43_3 : pluckerChunk 119 32 32 11 151 21 16 cML_v43 rIL_v43 264 40 23 1073010 48923485 = (1073010, 48923485) := by decide +kernel
private theorem hPK_v43_4 : pluckerChunk 119 32 32 11 151 21 16 cML_v43 rIL_v43 264 23 0 1073010 48923485 = (1073010, 48923485) := by decide +kernel
private theorem hPK_v43 : pluckerUGFast 119 32 32 11 151 21 = (1073010, 48923485) := by
  apply pluckerUGFast_of_chunk hMF_v43 hsB_v43 hML_v43 hRL_v43
  rw [show 32 + 151 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_v43_0]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_v43_1]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_v43_2]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_v43_3]
  exact hPK_v43_4

theorem entry43_3001 : proved 3001 3322 sheet43 := by
  change skewCheck 3001 3322 25000 10 ⟨87, 119, 32, 32, 11, 21, 448⟩ = true
  exact skewCheck_of_vals hTS_v43 hTR_v43 hPK_z43 hPK_v43 (by decide +kernel)

def sheet59 : Device := ⟨⟨70, 96, 28, 28, 11, 19, 264⟩, 271, 0⟩

private def cML_z59 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_z59 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210]
private theorem hMF_z59 : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem hsB_z59 : Nat.sqrt 216 = 14 := by decide +kernel
private theorem hML_z59 : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_z59 := by decide +kernel
private theorem hRL_z59 : buildRInf 0 216 200 1 = rIL_z59 := by decide +kernel
private theorem hPK_z59_0 : pluckerChunk 96 28 28 11 124 0 14 cML_z59 rIL_z59 216 40 112 0 0 = (376023, 1870655) := by decide +kernel
private theorem hPK_z59_1 : pluckerChunk 96 28 28 11 124 0 14 cML_z59 rIL_z59 216 40 72 376023 1870655 = (846250, 14179185) := by decide +kernel
private theorem hPK_z59_2 : pluckerChunk 96 28 28 11 124 0 14 cML_z59 rIL_z59 216 40 32 846250 14179185 = (980616, 22309031) := by decide +kernel
private theorem hPK_z59_3 : pluckerChunk 96 28 28 11 124 0 14 cML_z59 rIL_z59 216 32 0 980616 22309031 = (980815, 22327156) := by decide +kernel
private theorem hPK_z59 : pluckerUGFast 96 28 28 11 124 0 = (980815, 22327156) := by
  apply pluckerUGFast_of_chunk hMF_z59 hsB_z59 hML_z59 hRL_z59
  rw [show 28 + 124 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_z59_0]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_z59_1]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_z59_2]
  exact hPK_z59_3
private def cML_v59 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_v59 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192]
private theorem hMF_v59 : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem hsB_v59 : Nat.sqrt 216 = 14 := by decide +kernel
private theorem hML_v59 : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_v59 := by decide +kernel
private theorem hRL_v59 : buildRInf 19 216 200 1 = rIL_v59 := by decide +kernel
private theorem hTS_v59 : triStatsFast 96 28 28 11 = (17928, 981846, 317470) := by decide +kernel
private theorem hTR_v59_0 : triRankChunk 70 28 28 11 80 17 0 = 314860 := by decide +kernel
private theorem hTR_v59_1 : triRankChunk 70 28 28 11 17 0 314860 = 369137 := by decide +kernel
private theorem hTR_v59 : triRankFastB 70 96 28 28 11 = 369137 := by
  apply triRankFastB_of_chunk
  rw [show 96 + 1 = 80 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_v59_0]
  exact hTR_v59_1
private theorem hPK_v59_0 : pluckerChunk 96 28 28 11 124 19 14 cML_v59 rIL_v59 216 40 112 0 0 = (278553, 7077841) := by decide +kernel
private theorem hPK_v59_1 : pluckerChunk 96 28 28 11 124 19 14 cML_v59 rIL_v59 216 40 72 278553 7077841 = (523038, 19398490) := by decide +kernel
private theorem hPK_v59_2 : pluckerChunk 96 28 28 11 124 19 14 cML_v59 rIL_v59 216 40 32 523038 19398490 = (532173, 20133206) := by decide +kernel
private theorem hPK_v59_3 : pluckerChunk 96 28 28 11 124 19 14 cML_v59 rIL_v59 216 32 0 532173 20133206 = (532173, 20133206) := by decide +kernel
private theorem hPK_v59 : pluckerUGFast 96 28 28 11 124 19 = (532173, 20133206) := by
  apply pluckerUGFast_of_chunk hMF_v59 hsB_v59 hML_v59 hRL_v59
  rw [show 28 + 124 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_v59_0]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_v59_1]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_v59_2]
  exact hPK_v59_3

theorem entry59_2031 : proved 2031 2600 sheet59 := by
  change skewCheck 2031 2600 271 0 ⟨70, 96, 28, 28, 11, 19, 264⟩ = true
  exact skewCheck_of_vals hTS_v59 hTR_v59 hPK_z59 hPK_v59 (by decide +kernel)

def sheet75 : Device := ⟨⟨55, 75, 21, 21, 7, 3, 103⟩, 25000, 7⟩

private def cML_z75 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_z75 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112]
private theorem hMF_z75 : cFastB 21 21 7 96 21 21 = 120 := by decide +kernel
private theorem hsB_z75 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_z75 : buildCMid 21 21 7 96 (nmin (75 + 1) 21) 0 = cML_z75 := by decide +kernel
private theorem hRL_z75 : buildRInf 7 120 200 1 = rIL_z75 := by decide +kernel
private theorem hPK_z75_0 : pluckerChunk 75 21 21 7 96 7 10 cML_z75 rIL_z75 120 40 77 0 0 = (159794, 2505448) := by decide +kernel
private theorem hPK_z75_1 : pluckerChunk 75 21 21 7 96 7 10 cML_z75 rIL_z75 120 40 37 159794 2505448 = (241035, 5884748) := by decide +kernel
private theorem hPK_z75_2 : pluckerChunk 75 21 21 7 96 7 10 cML_z75 rIL_z75 120 37 0 241035 5884748 = (241043, 5885337) := by decide +kernel
private theorem hPK_z75 : pluckerUGFast 75 21 21 7 96 7 = (241043, 5885337) := by
  apply pluckerUGFast_of_chunk hMF_z75 hsB_z75 hML_z75 hRL_z75
  rw [show 21 + 96 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_z75_0]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_z75_1]
  exact hPK_z75_2
private def cML_v75 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_v75 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114]
private theorem hMF_v75 : cFastB 21 21 7 96 21 21 = 120 := by decide +kernel
private theorem hsB_v75 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_v75 : buildCMid 21 21 7 96 (nmin (75 + 1) 21) 0 = cML_v75 := by decide +kernel
private theorem hRL_v75 : buildRInf 3 120 200 1 = rIL_v75 := by decide +kernel
private theorem hTS_v75 : triStatsFast 75 21 21 7 = (7860, 334580, 101668) := by decide +kernel
private theorem hTR_v75_0 : triRankChunk 55 21 21 7 76 0 0 = 129584 := by decide +kernel
private theorem hTR_v75 : triRankFastB 55 75 21 21 7 = 129584 := by
  apply triRankFastB_of_chunk
  exact hTR_v75_0
private theorem hPK_v75_0 : pluckerChunk 75 21 21 7 96 3 10 cML_v75 rIL_v75 120 40 77 0 0 = (175261, 1935454) := by decide +kernel
private theorem hPK_v75_1 : pluckerChunk 75 21 21 7 96 3 10 cML_v75 rIL_v75 120 40 37 175261 1935454 = (281902, 5935571) := by decide +kernel
private theorem hPK_v75_2 : pluckerChunk 75 21 21 7 96 3 10 cML_v75 rIL_v75 120 37 0 281902 5935571 = (282996, 6008513) := by decide +kernel
private theorem hPK_v75 : pluckerUGFast 75 21 21 7 96 3 = (282996, 6008513) := by
  apply pluckerUGFast_of_chunk hMF_v75 hsB_v75 hML_v75 hRL_v75
  rw [show 21 + 96 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_v75_0]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_v75_1]
  exact hPK_v75_2

theorem entry75_3201 : proved 3201 3322 sheet75 := by
  change skewCheck 3201 3322 25000 7 ⟨55, 75, 21, 21, 7, 3, 103⟩ = true
  exact skewCheck_of_vals hTS_v75 hTR_v75 hPK_z75 hPK_v75 (by decide +kernel)

def sheet91 : Device := ⟨⟨47, 64, 20, 20, 8, 1, 70⟩, 69, 0⟩

private def cML_z91 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_z91 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem hMF_z91 : cFastB 20 20 8 84 20 20 = 117 := by decide +kernel
private theorem hsB_z91 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem hML_z91 : buildCMid 20 20 8 84 (nmin (64 + 1) 20) 0 = cML_z91 := by decide +kernel
private theorem hRL_z91 : buildRInf 0 117 200 1 = rIL_z91 := by decide +kernel
private theorem hPK_z91_0 : pluckerChunk 64 20 20 8 84 0 10 cML_z91 rIL_z91 117 40 64 0 0 = (153182, 1041624) := by decide +kernel
private theorem hPK_z91_1 : pluckerChunk 64 20 20 8 84 0 10 cML_z91 rIL_z91 117 40 24 153182 1041624 = (236558, 3566841) := by decide +kernel
private theorem hPK_z91_2 : pluckerChunk 64 20 20 8 84 0 10 cML_z91 rIL_z91 117 24 0 236558 3566841 = (236727, 3576883) := by decide +kernel
private theorem hPK_z91 : pluckerUGFast 64 20 20 8 84 0 = (236727, 3576883) := by
  apply pluckerUGFast_of_chunk hMF_z91 hsB_z91 hML_z91 hRL_z91
  rw [show 20 + 84 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_z91_0]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_z91_1]
  exact hPK_z91_2
private def cML_v91 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_v91 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem hMF_v91 : cFastB 20 20 8 84 20 20 = 117 := by decide +kernel
private theorem hsB_v91 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem hML_v91 : buildCMid 20 20 8 84 (nmin (64 + 1) 20) 0 = cML_v91 := by decide +kernel
private theorem hRL_v91 : buildRInf 1 117 200 1 = rIL_v91 := by decide +kernel
private theorem hTS_v91 : triStatsFast 64 20 20 8 = (6435, 236886, 81072) := by decide +kernel
private theorem hTR_v91_0 : triRankChunk 47 20 20 8 65 0 0 = 89312 := by decide +kernel
private theorem hTR_v91 : triRankFastB 47 64 20 20 8 = 89312 := by
  apply triRankFastB_of_chunk
  exact hTR_v91_0
private theorem hPK_v91_0 : pluckerChunk 64 20 20 8 84 1 10 cML_v91 rIL_v91 117 40 64 0 0 = (147863, 1232019) := by decide +kernel
private theorem hPK_v91_1 : pluckerChunk 64 20 20 8 84 1 10 cML_v91 rIL_v91 117 40 24 147863 1232019 = (220603, 3564053) := by decide +kernel
private theorem hPK_v91_2 : pluckerChunk 64 20 20 8 84 1 10 cML_v91 rIL_v91 117 24 0 220603 3564053 = (220613, 3564678) := by decide +kernel
private theorem hPK_v91 : pluckerUGFast 64 20 20 8 84 1 = (220613, 3564678) := by
  apply pluckerUGFast_of_chunk hMF_v91 hsB_v91 hML_v91 hRL_v91
  rw [show 20 + 84 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_v91_0]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_v91_1]
  exact hPK_v91_2

theorem entry91_2601 : proved 2601 2900 sheet91 := by
  change skewCheck 2601 2900 69 0 ⟨47, 64, 20, 20, 8, 1, 70⟩ = true
  exact skewCheck_of_vals hTS_v91 hTR_v91 hPK_z91 hPK_v91 (by decide +kernel)

def sheet107 : Device := ⟨⟨40, 54, 16, 16, 6, 1, 321⟩, 279, 0⟩

private def cML_z107 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_z107 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem hMF_z107 : cFastB 16 16 6 70 16 16 = 77 := by decide +kernel
private theorem hsB_z107 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem hML_z107 : buildCMid 16 16 6 70 (nmin (54 + 1) 16) 0 = cML_z107 := by decide +kernel
private theorem hRL_z107 : buildRInf 0 77 200 1 = rIL_z107 := by decide +kernel
private theorem hPK_z107_0 : pluckerChunk 54 16 16 6 70 0 8 cML_z107 rIL_z107 77 40 46 0 0 = (87314, 711749) := by decide +kernel
private theorem hPK_z107_1 : pluckerChunk 54 16 16 6 70 0 8 cML_z107 rIL_z107 77 40 6 87314 711749 = (111515, 1457833) := by decide +kernel
private theorem hPK_z107_2 : pluckerChunk 54 16 16 6 70 0 8 cML_z107 rIL_z107 77 6 0 111515 1457833 = (111515, 1457833) := by decide +kernel
private theorem hPK_z107 : pluckerUGFast 54 16 16 6 70 0 = (111515, 1457833) := by
  apply pluckerUGFast_of_chunk hMF_z107 hsB_z107 hML_z107 hRL_z107
  rw [show 16 + 70 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_z107_0]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_z107_1]
  exact hPK_z107_2
private def cML_v107 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_v107 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_v107 : cFastB 16 16 6 70 16 16 = 77 := by decide +kernel
private theorem hsB_v107 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem hML_v107 : buildCMid 16 16 6 70 (nmin (54 + 1) 16) 0 = cML_v107 := by decide +kernel
private theorem hRL_v107 : buildRInf 1 77 200 1 = rIL_v107 := by decide +kernel
private theorem hTS_v107 : triStatsFast 54 16 16 6 = (3619, 111650, 36099) := by decide +kernel
private theorem hTR_v107_0 : triRankChunk 40 16 16 6 55 0 0 = 43770 := by decide +kernel
private theorem hTR_v107 : triRankFastB 40 54 16 16 6 = 43770 := by
  apply triRankFastB_of_chunk
  exact hTR_v107_0
private theorem hPK_v107_0 : pluckerChunk 54 16 16 6 70 1 8 cML_v107 rIL_v107 77 40 46 0 0 = (83084, 809896) := by decide +kernel
private theorem hPK_v107_1 : pluckerChunk 54 16 16 6 70 1 8 cML_v107 rIL_v107 77 40 6 83084 809896 = (102817, 1451437) := by decide +kernel
private theorem hPK_v107_2 : pluckerChunk 54 16 16 6 70 1 8 cML_v107 rIL_v107 77 6 0 102817 1451437 = (102817, 1451437) := by decide +kernel
private theorem hPK_v107 : pluckerUGFast 54 16 16 6 70 1 = (102817, 1451437) := by
  apply pluckerUGFast_of_chunk hMF_v107 hsB_v107 hML_v107 hRL_v107
  rw [show 16 + 70 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_v107_0]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_v107_1]
  exact hPK_v107_2

theorem entry107_2031 : proved 2031 2600 sheet107 := by
  change skewCheck 2031 2600 279 0 ⟨40, 54, 16, 16, 6, 1, 321⟩ = true
  exact skewCheck_of_vals hTS_v107 hTR_v107 hPK_z107 hPK_v107 (by decide +kernel)


end Koala7039.Projection.Cases
