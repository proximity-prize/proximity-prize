import ProximityPrize.SubmissionLower.ProjectionRule7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 24000
namespace Koala7039.Projection
open Koala7000.MiddleBanks
def device2 : Device := ⟨⟨127, 174, 51, 51, 22, 29, 350⟩, 25000000, 22⟩

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 459, 480, 500, 519, 537, 554, 570, 585, 599, 612, 624, 635, 645, 654, 662, 669, 675, 680, 684, 687, 689]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685]
private theorem hMF_z2 : cFastB 51 51 22 225 51 51 = 690 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 690 = 26 := by decide +kernel
private theorem hML_z2 : buildCMid 51 51 22 225 (nmin (174 + 1) 51) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 22 690 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 174 51 51 22 225 22 26 cML_z2 rIL_z2 690 40 236 0 0 = (800051, 20819034) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 174 51 51 22 225 22 26 cML_z2 rIL_z2 690 40 196 800051 20819034 = (3694772, 132455108) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 174 51 51 22 225 22 26 cML_z2 rIL_z2 690 40 156 3694772 132455108 = (5691532, 283735048) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 174 51 51 22 225 22 26 cML_z2 rIL_z2 690 40 116 5691532 283735048 = (6584548, 385578321) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 174 51 51 22 225 22 26 cML_z2 rIL_z2 690 40 76 6584548 385578321 = (6655234, 395956131) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 174 51 51 22 225 22 26 cML_z2 rIL_z2 690 40 36 6655234 395956131 = (6655234, 395956131) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 174 51 51 22 225 22 26 cML_z2 rIL_z2 690 36 0 6655234 395956131 = (6655234, 395956131) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 174 51 51 22 225 22 = (6655234, 395956131) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 51 + 225 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  exact hPK_z2_6
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 459, 480, 500, 519, 537, 554, 570, 585, 599, 612, 624, 635, 645, 654, 662, 669, 675, 680, 684, 687, 689]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675]
private theorem hMF_v2 : cFastB 51 51 22 225 51 51 = 690 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 690 = 26 := by decide +kernel
private theorem hML_v2 : buildCMid 51 51 22 225 (nmin (174 + 1) 51) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 29 690 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 174 51 51 22 = (103155, 10248685, 3380517) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 127 51 51 22 80 95 0 = 563444 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 127 51 51 22 80 15 563444 = 3752639 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 127 51 51 22 15 0 3752639 = 3831859 := by decide +kernel
private theorem hTR_v2 : triRankFastB 127 174 51 51 22 = 3831859 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 174 51 51 22 225 29 26 cML_v2 rIL_v2 690 40 236 0 0 = (758401, 25046068) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 174 51 51 22 225 29 26 cML_v2 rIL_v2 690 40 196 758401 25046068 = (3468082, 148646203) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 174 51 51 22 225 29 26 cML_v2 rIL_v2 690 40 156 3468082 148646203 = (5268082, 297608103) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 174 51 51 22 225 29 26 cML_v2 rIL_v2 690 40 116 5268082 297608103 = (5967246, 381780151) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 174 51 51 22 225 29 26 cML_v2 rIL_v2 690 40 76 5967246 381780151 = (5991082, 385440370) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 174 51 51 22 225 29 26 cML_v2 rIL_v2 690 40 36 5991082 385440370 = (5991082, 385440370) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 174 51 51 22 225 29 26 cML_v2 rIL_v2 690 36 0 5991082 385440370 = (5991082, 385440370) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 174 51 51 22 225 29 = (5991082, 385440370) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 51 + 225 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  exact hPK_v2_6

theorem checked2_2031 : proved 2031 2340 device2 := by
  change skewCheck 2031 2340 25000000 22 ⟨127, 174, 51, 51, 22, 29, 350⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

def device11 : Device := ⟨⟨89, 122, 35, 35, 12, 11, 131⟩, 8500000, 12⟩

private def cML_z11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_z11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295]
private theorem hMF_z11 : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem hsB_z11 : Nat.sqrt 312 = 17 := by decide +kernel
private theorem hML_z11 : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_z11 := by decide +kernel
private theorem hRL_z11 : buildRInf 12 312 200 1 = rIL_z11 := by decide +kernel
private theorem hPK_z11_0 : pluckerChunk 122 35 35 12 157 12 17 cML_z11 rIL_z11 312 40 152 0 0 = (508658, 8519045) := by decide +kernel
private theorem hPK_z11_1 : pluckerChunk 122 35 35 12 157 12 17 cML_z11 rIL_z11 312 40 112 508658 8519045 = (1306323, 40246887) := by decide +kernel
private theorem hPK_z11_2 : pluckerChunk 122 35 35 12 157 12 17 cML_z11 rIL_z11 312 40 72 1306323 40246887 = (1605428, 63212016) := by decide +kernel
private theorem hPK_z11_3 : pluckerChunk 122 35 35 12 157 12 17 cML_z11 rIL_z11 312 40 32 1605428 63212016 = (1611314, 63849041) := by decide +kernel
private theorem hPK_z11_4 : pluckerChunk 122 35 35 12 157 12 17 cML_z11 rIL_z11 312 32 0 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem hPK_z11 : pluckerUGFast 122 35 35 12 157 12 = (1611314, 63849041) := by
  apply pluckerUGFast_of_chunk hMF_z11 hsB_z11 hML_z11 hRL_z11
  rw [show 35 + 157 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_z11_0]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_z11_1]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_z11_2]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_z11_3]
  exact hPK_z11_4
private def cML_v11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_v11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308]
private theorem hMF_v11 : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem hsB_v11 : Nat.sqrt 312 = 17 := by decide +kernel
private theorem hML_v11 : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_v11 := by decide +kernel
private theorem hRL_v11 : buildRInf 11 312 200 1 = rIL_v11 := by decide +kernel
private theorem hTS_v11 : triStatsFast 122 35 35 12 = (32916, 2286232, 715806) := by decide +kernel
private theorem hTR_v11_0 : triRankChunk 89 35 35 12 80 43 0 = 382277 := by decide +kernel
private theorem hTR_v11_1 : triRankChunk 89 35 35 12 43 0 382277 = 863329 := by decide +kernel
private theorem hTR_v11 : triRankFastB 89 122 35 35 12 = 863329 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 80 + 43 by decide, triRankChunk_add, Nat.zero_add, hTR_v11_0]
  exact hTR_v11_1
private theorem hPK_v11_0 : pluckerChunk 122 35 35 12 157 11 17 cML_v11 rIL_v11 312 40 152 0 0 = (514250, 8091406) := by decide +kernel
private theorem hPK_v11_1 : pluckerChunk 122 35 35 12 157 11 17 cML_v11 rIL_v11 312 40 112 514250 8091406 = (1326319, 39473529) := by decide +kernel
private theorem hPK_v11_2 : pluckerChunk 122 35 35 12 157 11 17 cML_v11 rIL_v11 312 40 72 1326319 39473529 = (1639649, 63225390) := by decide +kernel
private theorem hPK_v11_3 : pluckerChunk 122 35 35 12 157 11 17 cML_v11 rIL_v11 312 40 32 1639649 63225390 = (1647600, 64076409) := by decide +kernel
private theorem hPK_v11_4 : pluckerChunk 122 35 35 12 157 11 17 cML_v11 rIL_v11 312 32 0 1647600 64076409 = (1647600, 64076409) := by decide +kernel
private theorem hPK_v11 : pluckerUGFast 122 35 35 12 157 11 = (1647600, 64076409) := by
  apply pluckerUGFast_of_chunk hMF_v11 hsB_v11 hML_v11 hRL_v11
  rw [show 35 + 157 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_v11_0]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_v11_1]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_v11_2]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_v11_3]
  exact hPK_v11_4

theorem checked11_3201 : proved 3201 3429 device11 := by
  change skewCheck 3201 3429 8500000 12 ⟨89, 122, 35, 35, 12, 11, 131⟩ = true
  exact skewCheck_of_vals hTS_v11 hTR_v11 hPK_z11 hPK_v11 (by decide +kernel)

def device20 : Device := ⟨⟨73, 99, 31, 31, 13, 10, 87⟩, 459, 1⟩

private def cML_z20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_z20 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem hMF_z20 : cFastB 31 31 13 130 31 31 = 266 := by decide +kernel
private theorem hsB_z20 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem hML_z20 : buildCMid 31 31 13 130 (nmin (99 + 1) 31) 0 = cML_z20 := by decide +kernel
private theorem hRL_z20 : buildRInf 1 266 200 1 = rIL_z20 := by decide +kernel
private theorem hPK_z20_0 : pluckerChunk 99 31 31 13 130 1 16 cML_z20 rIL_z20 266 40 121 0 0 = (425748, 2403359) := by decide +kernel
private theorem hPK_z20_1 : pluckerChunk 99 31 31 13 130 1 16 cML_z20 rIL_z20 266 40 81 425748 2403359 = (1029849, 17806333) := by decide +kernel
private theorem hPK_z20_2 : pluckerChunk 99 31 31 13 130 1 16 cML_z20 rIL_z20 266 40 41 1029849 17806333 = (1219135, 29216747) := by decide +kernel
private theorem hPK_z20_3 : pluckerChunk 99 31 31 13 130 1 16 cML_z20 rIL_z20 266 40 1 1219135 29216747 = (1220349, 29326423) := by decide +kernel
private theorem hPK_z20_4 : pluckerChunk 99 31 31 13 130 1 16 cML_z20 rIL_z20 266 1 0 1220349 29326423 = (1220349, 29326423) := by decide +kernel
private theorem hPK_z20 : pluckerUGFast 99 31 31 13 130 1 = (1220349, 29326423) := by
  apply pluckerUGFast_of_chunk hMF_z20 hsB_z20 hML_z20 hRL_z20
  rw [show 31 + 130 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_z20_0]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_z20_1]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_z20_2]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_z20_3]
  exact hPK_z20_4
private def cML_v20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_v20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255]
private theorem hMF_v20 : cFastB 31 31 13 130 31 31 = 266 := by decide +kernel
private theorem hsB_v20 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem hML_v20 : buildCMid 31 31 13 130 (nmin (99 + 1) 31) 0 = cML_v20 := by decide +kernel
private theorem hRL_v20 : buildRInf 10 266 200 1 = rIL_v20 := by decide +kernel
private theorem hTS_v20 : triStatsFast 99 31 31 13 = (22477, 1280657, 443744) := by decide +kernel
private theorem hTR_v20_0 : triRankChunk 73 31 31 13 80 20 0 = 396247 := by decide +kernel
private theorem hTR_v20_1 : triRankChunk 73 31 31 13 20 0 396247 = 483574 := by decide +kernel
private theorem hTR_v20 : triRankFastB 73 99 31 31 13 = 483574 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_v20_0]
  exact hTR_v20_1
private theorem hPK_v20_0 : pluckerChunk 99 31 31 13 130 10 16 cML_v20 rIL_v20 266 40 121 0 0 = (374220, 5756103) := by decide +kernel
private theorem hPK_v20_1 : pluckerChunk 99 31 31 13 130 10 16 cML_v20 rIL_v20 266 40 81 374220 5756103 = (821300, 23447923) := by decide +kernel
private theorem hPK_v20_2 : pluckerChunk 99 31 31 13 130 10 16 cML_v20 rIL_v20 266 40 41 821300 23447923 = (888970, 28281203) := by decide +kernel
private theorem hPK_v20_3 : pluckerChunk 99 31 31 13 130 10 16 cML_v20 rIL_v20 266 40 1 888970 28281203 = (888970, 28281203) := by decide +kernel
private theorem hPK_v20_4 : pluckerChunk 99 31 31 13 130 10 16 cML_v20 rIL_v20 266 1 0 888970 28281203 = (888970, 28281203) := by decide +kernel
private theorem hPK_v20 : pluckerUGFast 99 31 31 13 130 10 = (888970, 28281203) := by
  apply pluckerUGFast_of_chunk hMF_v20 hsB_v20 hML_v20 hRL_v20
  rw [show 31 + 130 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_v20_0]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_v20_1]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_v20_2]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_v20_3]
  exact hPK_v20_4

theorem checked20_2031 : proved 2031 2340 device20 := by
  change skewCheck 2031 2340 459 1 ⟨73, 99, 31, 31, 13, 10, 87⟩ = true
  exact skewCheck_of_vals hTS_v20 hTR_v20 hPK_z20 hPK_v20 (by decide +kernel)

def device29 : Device := ⟨⟨56, 77, 22, 22, 7, 2, 107⟩, 8500000, 7⟩

private def cML_z29 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 100, 107, 113, 118, 122, 125, 127]
private def rIL_z29 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem hMF_z29 : cFastB 22 22 7 99 22 22 = 128 := by decide +kernel
private theorem hsB_z29 : Nat.sqrt 128 = 11 := by decide +kernel
private theorem hML_z29 : buildCMid 22 22 7 99 (nmin (77 + 1) 22) 0 = cML_z29 := by decide +kernel
private theorem hRL_z29 : buildRInf 7 128 200 1 = rIL_z29 := by decide +kernel
private theorem hPK_z29_0 : pluckerChunk 77 22 22 7 99 7 11 cML_z29 rIL_z29 128 40 81 0 0 = (173752, 2672797) := by decide +kernel
private theorem hPK_z29_1 : pluckerChunk 77 22 22 7 99 7 11 cML_z29 rIL_z29 128 40 41 173752 2672797 = (271536, 6733639) := by decide +kernel
private theorem hPK_z29_2 : pluckerChunk 77 22 22 7 99 7 11 cML_z29 rIL_z29 128 40 1 271536 6733639 = (271695, 6745155) := by decide +kernel
private theorem hPK_z29_3 : pluckerChunk 77 22 22 7 99 7 11 cML_z29 rIL_z29 128 1 0 271695 6745155 = (271695, 6745155) := by decide +kernel
private theorem hPK_z29 : pluckerUGFast 77 22 22 7 99 7 = (271695, 6745155) := by
  apply pluckerUGFast_of_chunk hMF_z29 hsB_z29 hML_z29 hRL_z29
  rw [show 22 + 99 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_z29_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_z29_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_z29_2]
  exact hPK_z29_3
private def cML_v29 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 100, 107, 113, 118, 122, 125, 127]
private def rIL_v29 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem hMF_v29 : cFastB 22 22 7 99 22 22 = 128 := by decide +kernel
private theorem hsB_v29 : Nat.sqrt 128 = 11 := by decide +kernel
private theorem hML_v29 : buildCMid 22 22 7 99 (nmin (77 + 1) 22) 0 = cML_v29 := by decide +kernel
private theorem hRL_v29 : buildRInf 2 128 200 1 = rIL_v29 := by decide +kernel
private theorem hTS_v29 : triStatsFast 77 22 22 7 = (8576, 375648, 115332) := by decide +kernel
private theorem hTR_v29_0 : triRankChunk 56 22 22 7 78 0 0 = 141968 := by decide +kernel
private theorem hTR_v29 : triRankFastB 56 77 22 22 7 = 141968 := by
  apply triRankFastB_of_chunk
  exact hTR_v29_0
private theorem hPK_v29_0 : pluckerChunk 77 22 22 7 99 2 11 cML_v29 rIL_v29 128 40 81 0 0 = (194535, 1833981) := by decide +kernel
private theorem hPK_v29_1 : pluckerChunk 77 22 22 7 99 2 11 cML_v29 rIL_v29 128 40 41 194535 1833981 = (329933, 6654603) := by decide +kernel
private theorem hPK_v29_2 : pluckerChunk 77 22 22 7 99 2 11 cML_v29 rIL_v29 128 40 1 329933 6654603 = (333972, 6915631) := by decide +kernel
private theorem hPK_v29_3 : pluckerChunk 77 22 22 7 99 2 11 cML_v29 rIL_v29 128 1 0 333972 6915631 = (333972, 6915631) := by decide +kernel
private theorem hPK_v29 : pluckerUGFast 77 22 22 7 99 2 = (333972, 6915631) := by
  apply pluckerUGFast_of_chunk hMF_v29 hsB_v29 hML_v29 hRL_v29
  rw [show 22 + 99 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_v29_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_v29_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_v29_2]
  exact hPK_v29_3

theorem checked29_2901 : proved 2901 3200 device29 := by
  change skewCheck 2901 3200 8500000 7 ⟨56, 77, 22, 22, 7, 2, 107⟩ = true
  exact skewCheck_of_vals hTS_v29 hTR_v29 hPK_z29 hPK_v29 (by decide +kernel)

def device38 : Device := ⟨⟨47, 64, 19, 19, 8, 3, 70⟩, 199, 1⟩

private def cML_z38 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_z38 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem hMF_z38 : cFastB 19 19 8 83 19 19 = 108 := by decide +kernel
private theorem hsB_z38 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem hML_z38 : buildCMid 19 19 8 83 (nmin (64 + 1) 19) 0 = cML_z38 := by decide +kernel
private theorem hRL_z38 : buildRInf 1 108 200 1 = rIL_z38 := by decide +kernel
private theorem hPK_z38_0 : pluckerChunk 64 19 19 8 83 1 10 cML_z38 rIL_z38 108 40 62 0 0 = (139335, 1209379) := by decide +kernel
private theorem hPK_z38_1 : pluckerChunk 64 19 19 8 83 1 10 cML_z38 rIL_z38 108 40 22 139335 1209379 = (204335, 3347453) := by decide +kernel
private theorem hPK_z38_2 : pluckerChunk 64 19 19 8 83 1 10 cML_z38 rIL_z38 108 22 0 204335 3347453 = (204336, 3347517) := by decide +kernel
private theorem hPK_z38 : pluckerUGFast 64 19 19 8 83 1 = (204336, 3347517) := by
  apply pluckerUGFast_of_chunk hMF_z38 hsB_z38 hML_z38 hRL_z38
  rw [show 19 + 83 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_z38_0]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_z38_1]
  exact hPK_z38_2
private def cML_v38 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_v38 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103]
private theorem hMF_v38 : cFastB 19 19 8 83 19 19 = 108 := by decide +kernel
private theorem hsB_v38 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem hML_v38 : buildCMid 19 19 8 83 (nmin (64 + 1) 19) 0 = cML_v38 := by decide +kernel
private theorem hRL_v38 : buildRInf 3 108 200 1 = rIL_v38 := by decide +kernel
private theorem hTS_v38 : triStatsFast 64 19 19 8 = (5994, 219276, 72252) := by decide +kernel
private theorem hTR_v38_0 : triRankChunk 47 19 19 8 65 0 0 = 83879 := by decide +kernel
private theorem hTR_v38 : triRankFastB 47 64 19 19 8 = 83879 := by
  apply triRankFastB_of_chunk
  exact hTR_v38_0
private theorem hPK_v38_0 : pluckerChunk 64 19 19 8 83 3 10 cML_v38 rIL_v38 108 40 62 0 0 = (130321, 1493475) := by decide +kernel
private theorem hPK_v38_1 : pluckerChunk 64 19 19 8 83 3 10 cML_v38 rIL_v38 108 40 22 130321 1493475 = (181442, 3312200) := by decide +kernel
private theorem hPK_v38_2 : pluckerChunk 64 19 19 8 83 3 10 cML_v38 rIL_v38 108 22 0 181442 3312200 = (181442, 3312200) := by decide +kernel
private theorem hPK_v38 : pluckerUGFast 64 19 19 8 83 3 = (181442, 3312200) := by
  apply pluckerUGFast_of_chunk hMF_v38 hsB_v38 hML_v38 hRL_v38
  rw [show 19 + 83 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_v38_0]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_v38_1]
  exact hPK_v38_2

theorem checked38_2901 : proved 2901 3200 device38 := by
  change skewCheck 2901 3200 199 1 ⟨47, 64, 19, 19, 8, 3, 70⟩ = true
  exact skewCheck_of_vals hTS_v38 hTR_v38 hPK_z38 hPK_v38 (by decide +kernel)

def device47 : Device := ⟨⟨36, 49, 15, 15, 6, 0, 164⟩, 99, 0⟩

private def cML_z47 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_z47 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem hMF_z47 : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem hsB_z47 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_z47 : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_z47 := by decide +kernel
private theorem hRL_z47 : buildRInf 0 70 200 1 = rIL_z47 := by decide +kernel
private theorem hPK_z47_0 : pluckerChunk 49 15 15 6 64 0 8 cML_z47 rIL_z47 70 40 39 0 0 = (70158, 583307) := by decide +kernel
private theorem hPK_z47_1 : pluckerChunk 49 15 15 6 64 0 8 cML_z47 rIL_z47 70 39 0 70158 583307 = (83574, 986505) := by decide +kernel
private theorem hPK_z47 : pluckerUGFast 49 15 15 6 64 0 = (83574, 986505) := by
  apply pluckerUGFast_of_chunk hMF_z47 hsB_z47 hML_z47 hRL_z47
  rw [show 15 + 64 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_z47_0]
  exact hPK_z47_1
private def cML_v47 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_v47 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem hMF_v47 : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem hsB_v47 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_v47 : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_v47 := by decide +kernel
private theorem hRL_v47 : buildRInf 0 70 200 1 = rIL_v47 := by decide +kernel
private theorem hTS_v47 : triStatsFast 49 15 15 6 = (2975, 83615, 28000) := by decide +kernel
private theorem hTR_v47_0 : triRankChunk 36 15 15 6 50 0 0 = 31933 := by decide +kernel
private theorem hTR_v47 : triRankFastB 36 49 15 15 6 = 31933 := by
  apply triRankFastB_of_chunk
  exact hTR_v47_0
private theorem hPK_v47_0 : pluckerChunk 49 15 15 6 64 0 8 cML_v47 rIL_v47 70 40 39 0 0 = (70158, 583307) := by decide +kernel
private theorem hPK_v47_1 : pluckerChunk 49 15 15 6 64 0 8 cML_v47 rIL_v47 70 39 0 70158 583307 = (83574, 986505) := by decide +kernel
private theorem hPK_v47 : pluckerUGFast 49 15 15 6 64 0 = (83574, 986505) := by
  apply pluckerUGFast_of_chunk hMF_v47 hsB_v47 hML_v47 hRL_v47
  rw [show 15 + 64 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_v47_0]
  exact hPK_v47_1

theorem checked47_2341 : proved 2341 2600 device47 := by
  change skewCheck 2341 2600 99 0 ⟨36, 49, 15, 15, 6, 0, 164⟩ = true
  exact skewCheck_of_vals hTS_v47 hTR_v47 hPK_z47 hPK_v47 (by decide +kernel)

def device56 : Device := ⟨⟨26, 36, 10, 10, 4, 0, 219⟩, 99, 0⟩

private def cML_z56 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 29, 32, 34]
private def rIL_z56 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem hMF_z56 : cFastB 10 10 4 46 10 10 = 35 := by decide +kernel
private theorem hsB_z56 : Nat.sqrt 35 = 5 := by decide +kernel
private theorem hML_z56 : buildCMid 10 10 4 46 (nmin (36 + 1) 10) 0 = cML_z56 := by decide +kernel
private theorem hRL_z56 : buildRInf 0 35 200 1 = rIL_z56 := by decide +kernel
private theorem hPK_z56_0 : pluckerChunk 36 10 10 4 46 0 5 cML_z56 rIL_z56 35 40 16 0 0 = (22586, 199580) := by decide +kernel
private theorem hPK_z56_1 : pluckerChunk 36 10 10 4 46 0 5 cML_z56 rIL_z56 35 16 0 22586 199580 = (22855, 207836) := by decide +kernel
private theorem hPK_z56 : pluckerUGFast 36 10 10 4 46 0 = (22855, 207836) := by
  apply pluckerUGFast_of_chunk hMF_z56 hsB_z56 hML_z56 hRL_z56
  rw [show 10 + 46 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_z56_0]
  exact hPK_z56_1
private def cML_v56 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 29, 32, 34]
private def rIL_v56 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem hMF_v56 : cFastB 10 10 4 46 10 10 = 35 := by decide +kernel
private theorem hsB_v56 : Nat.sqrt 35 = 5 := by decide +kernel
private theorem hML_v56 : buildCMid 10 10 4 46 (nmin (36 + 1) 10) 0 = cML_v56 := by decide +kernel
private theorem hRL_v56 : buildRInf 0 35 200 1 = rIL_v56 := by decide +kernel
private theorem hTS_v56 : triStatsFast 36 10 10 4 = (1120, 22855, 6990) := by decide +kernel
private theorem hTR_v56_0 : triRankChunk 26 10 10 4 37 0 0 = 8700 := by decide +kernel
private theorem hTR_v56 : triRankFastB 26 36 10 10 4 = 8700 := by
  apply triRankFastB_of_chunk
  exact hTR_v56_0
private theorem hPK_v56_0 : pluckerChunk 36 10 10 4 46 0 5 cML_v56 rIL_v56 35 40 16 0 0 = (22586, 199580) := by decide +kernel
private theorem hPK_v56_1 : pluckerChunk 36 10 10 4 46 0 5 cML_v56 rIL_v56 35 16 0 22586 199580 = (22855, 207836) := by decide +kernel
private theorem hPK_v56 : pluckerUGFast 36 10 10 4 46 0 = (22855, 207836) := by
  apply pluckerUGFast_of_chunk hMF_v56 hsB_v56 hML_v56 hRL_v56
  rw [show 10 + 46 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_v56_0]
  exact hPK_v56_1

theorem checked56_3201 : proved 3201 3429 device56 := by
  change skewCheck 3201 3429 99 0 ⟨26, 36, 10, 10, 4, 0, 219⟩ = true
  exact skewCheck_of_vals hTS_v56 hTR_v56 hPK_z56 hPK_v56 (by decide +kernel)


end Koala7039.Projection
