import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet4 : Device := ⟨⟨121, 166, 47, 47, 16, 31, 368⟩, 25000000, 16⟩

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 357, 374, 391, 408, 424, 439, 453, 466, 478, 489, 499, 508, 516, 523, 529, 534, 538, 541, 543]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522]
private theorem hMF_z4 : cFastB 47 47 16 213 47 47 = 544 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 544 = 23 := by decide +kernel
private theorem hML_z4 : buildCMid 47 47 16 213 (nmin (166 + 1) 47) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 16 544 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 166 47 47 16 213 16 23 cML_z4 rIL_z4 544 40 220 0 0 = (783492, 15727430) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 166 47 47 16 213 16 23 cML_z4 rIL_z4 544 40 180 783492 15727430 = (3076199, 96651337) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 166 47 47 16 213 16 23 cML_z4 rIL_z4 544 40 140 3076199 96651337 = (4564239, 206208457) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 166 47 47 16 213 16 23 cML_z4 rIL_z4 544 40 100 4564239 206208457 = (5182504, 275165470) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 166 47 47 16 213 16 23 cML_z4 rIL_z4 544 40 60 5182504 275165470 = (5213550, 279640612) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 166 47 47 16 213 16 23 cML_z4 rIL_z4 544 40 20 5213550 279640612 = (5213550, 279640612) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 166 47 47 16 213 16 23 cML_z4 rIL_z4 544 20 0 5213550 279640612 = (5213550, 279640612) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 166 47 47 16 213 16 = (5213550, 279640612) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 47 + 213 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  exact hPK_z4_6
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 357, 374, 391, 408, 424, 439, 453, 466, 478, 489, 499, 508, 516, 523, 529, 534, 538, 541, 543]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507]
private theorem hMF_v4 : cFastB 47 47 16 213 47 47 = 544 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 544 = 23 := by decide +kernel
private theorem hML_v4 : buildCMid 47 47 16 213 (nmin (166 + 1) 47) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 31 544 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 166 47 47 16 = (78064, 7366848, 2282488) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 121 47 47 16 80 87 0 = 461124 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 121 47 47 16 80 7 461124 = 2770189 := by decide +kernel
private theorem hTR_v4_2 : triRankChunk 121 47 47 16 7 0 2770189 = 2779975 := by decide +kernel
private theorem hTR_v4 : triRankFastB 121 166 47 47 16 = 2779975 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_1]
  exact hTR_v4_2
private theorem hPK_v4_0 : pluckerChunk 166 47 47 16 213 31 23 cML_v4 rIL_v4 544 40 220 0 0 = (694752, 24371810) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 166 47 47 16 213 31 23 cML_v4 rIL_v4 544 40 180 694752 24371810 = (2661175, 123654485) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 166 47 47 16 213 31 23 cML_v4 rIL_v4 544 40 140 2661175 123654485 = (3813255, 225830605) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 166 47 47 16 213 31 23 cML_v4 rIL_v4 544 40 100 3813255 225830605 = (4119349, 263849246) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 166 47 47 16 213 31 23 cML_v4 rIL_v4 544 40 60 4119349 263849246 = (4119386, 263855273) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 166 47 47 16 213 31 23 cML_v4 rIL_v4 544 40 20 4119386 263855273 = (4119386, 263855273) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 166 47 47 16 213 31 23 cML_v4 rIL_v4 544 20 0 4119386 263855273 = (4119386, 263855273) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 166 47 47 16 213 31 = (4119386, 263855273) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 47 + 213 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  exact hPK_v4_6

theorem entry4_2751 : proved 2751 2900 sheet4 := by
  change skewCheck 2751 2900 25000000 16 ⟨121, 166, 47, 47, 16, 31, 368⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

def sheet32 : Device := ⟨⟨89, 122, 35, 35, 12, 11, 131⟩, 8500000, 12⟩

private def cML_z32 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_z32 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295]
private theorem hMF_z32 : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem hsB_z32 : Nat.sqrt 312 = 17 := by decide +kernel
private theorem hML_z32 : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_z32 := by decide +kernel
private theorem hRL_z32 : buildRInf 12 312 200 1 = rIL_z32 := by decide +kernel
private theorem hPK_z32_0 : pluckerChunk 122 35 35 12 157 12 17 cML_z32 rIL_z32 312 40 152 0 0 = (508658, 8519045) := by decide +kernel
private theorem hPK_z32_1 : pluckerChunk 122 35 35 12 157 12 17 cML_z32 rIL_z32 312 40 112 508658 8519045 = (1306323, 40246887) := by decide +kernel
private theorem hPK_z32_2 : pluckerChunk 122 35 35 12 157 12 17 cML_z32 rIL_z32 312 40 72 1306323 40246887 = (1605428, 63212016) := by decide +kernel
private theorem hPK_z32_3 : pluckerChunk 122 35 35 12 157 12 17 cML_z32 rIL_z32 312 40 32 1605428 63212016 = (1611314, 63849041) := by decide +kernel
private theorem hPK_z32_4 : pluckerChunk 122 35 35 12 157 12 17 cML_z32 rIL_z32 312 32 0 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem hPK_z32 : pluckerUGFast 122 35 35 12 157 12 = (1611314, 63849041) := by
  apply pluckerUGFast_of_chunk hMF_z32 hsB_z32 hML_z32 hRL_z32
  rw [show 35 + 157 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_z32_0]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_z32_1]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_z32_2]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_z32_3]
  exact hPK_z32_4
private def cML_v32 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_v32 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308]
private theorem hMF_v32 : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem hsB_v32 : Nat.sqrt 312 = 17 := by decide +kernel
private theorem hML_v32 : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_v32 := by decide +kernel
private theorem hRL_v32 : buildRInf 11 312 200 1 = rIL_v32 := by decide +kernel
private theorem hTS_v32 : triStatsFast 122 35 35 12 = (32916, 2286232, 715806) := by decide +kernel
private theorem hTR_v32_0 : triRankChunk 89 35 35 12 80 43 0 = 382277 := by decide +kernel
private theorem hTR_v32_1 : triRankChunk 89 35 35 12 43 0 382277 = 863329 := by decide +kernel
private theorem hTR_v32 : triRankFastB 89 122 35 35 12 = 863329 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 80 + 43 by decide, triRankChunk_add, Nat.zero_add, hTR_v32_0]
  exact hTR_v32_1
private theorem hPK_v32_0 : pluckerChunk 122 35 35 12 157 11 17 cML_v32 rIL_v32 312 40 152 0 0 = (514250, 8091406) := by decide +kernel
private theorem hPK_v32_1 : pluckerChunk 122 35 35 12 157 11 17 cML_v32 rIL_v32 312 40 112 514250 8091406 = (1326319, 39473529) := by decide +kernel
private theorem hPK_v32_2 : pluckerChunk 122 35 35 12 157 11 17 cML_v32 rIL_v32 312 40 72 1326319 39473529 = (1639649, 63225390) := by decide +kernel
private theorem hPK_v32_3 : pluckerChunk 122 35 35 12 157 11 17 cML_v32 rIL_v32 312 40 32 1639649 63225390 = (1647600, 64076409) := by decide +kernel
private theorem hPK_v32_4 : pluckerChunk 122 35 35 12 157 11 17 cML_v32 rIL_v32 312 32 0 1647600 64076409 = (1647600, 64076409) := by decide +kernel
private theorem hPK_v32 : pluckerUGFast 122 35 35 12 157 11 = (1647600, 64076409) := by
  apply pluckerUGFast_of_chunk hMF_v32 hsB_v32 hML_v32 hRL_v32
  rw [show 35 + 157 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_v32_0]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_v32_1]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_v32_2]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_v32_3]
  exact hPK_v32_4

theorem entry32_3201 : proved 3201 3429 sheet32 := by
  change skewCheck 3201 3429 8500000 12 ⟨89, 122, 35, 35, 12, 11, 131⟩ = true
  exact skewCheck_of_vals hTS_v32 hTR_v32 hPK_z32 hPK_v32 (by decide +kernel)

def sheet60 : Device := ⟨⟨75, 102, 32, 32, 14, 15, 95⟩, 279, 1⟩

private def cML_z60 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_z60 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem hMF_z60 : cFastB 32 32 14 134 32 32 = 285 := by decide +kernel
private theorem hsB_z60 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem hML_z60 : buildCMid 32 32 14 134 (nmin (102 + 1) 32) 0 = cML_z60 := by decide +kernel
private theorem hRL_z60 : buildRInf 1 285 200 1 = rIL_z60 := by decide +kernel
private theorem hPK_z60_0 : pluckerChunk 102 32 32 14 134 1 16 cML_z60 rIL_z60 285 40 126 0 0 = (454516, 2496502) := by decide +kernel
private theorem hPK_z60_1 : pluckerChunk 102 32 32 14 134 1 16 cML_z60 rIL_z60 285 40 86 454516 2496502 = (1143168, 19400553) := by decide +kernel
private theorem hPK_z60_2 : pluckerChunk 102 32 32 14 134 1 16 cML_z60 rIL_z60 285 40 46 1143168 19400553 = (1385137, 33896654) := by decide +kernel
private theorem hPK_z60_3 : pluckerChunk 102 32 32 14 134 1 16 cML_z60 rIL_z60 285 40 6 1385137 33896654 = (1389513, 34288188) := by decide +kernel
private theorem hPK_z60_4 : pluckerChunk 102 32 32 14 134 1 16 cML_z60 rIL_z60 285 6 0 1389513 34288188 = (1389513, 34288188) := by decide +kernel
private theorem hPK_z60 : pluckerUGFast 102 32 32 14 134 1 = (1389513, 34288188) := by
  apply pluckerUGFast_of_chunk hMF_z60 hsB_z60 hML_z60 hRL_z60
  rw [show 32 + 134 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_z60_0]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_z60_1]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_z60_2]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_z60_3]
  exact hPK_z60_4
private def cML_v60 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_v60 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265]
private theorem hMF_v60 : cFastB 32 32 14 134 32 32 = 285 := by decide +kernel
private theorem hsB_v60 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem hML_v60 : buildCMid 32 32 14 134 (nmin (102 + 1) 32) 0 = cML_v60 := by decide +kernel
private theorem hRL_v60 : buildRInf 15 285 200 1 = rIL_v60 := by decide +kernel
private theorem hTS_v60 : triStatsFast 102 32 32 14 = (24795, 1455970, 507695) := by decide +kernel
private theorem hTR_v60_0 : triRankChunk 75 32 32 14 80 23 0 = 418639 := by decide +kernel
private theorem hTR_v60_1 : triRankChunk 75 32 32 14 23 0 418639 = 545544 := by decide +kernel
private theorem hTR_v60 : triRankFastB 75 102 32 32 14 = 545544 := by
  apply triRankFastB_of_chunk
  rw [show 102 + 1 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_v60_0]
  exact hTR_v60_1
private theorem hPK_v60_0 : pluckerChunk 102 32 32 14 134 15 16 cML_v60 rIL_v60 285 40 126 0 0 = (374523, 7568941) := by decide +kernel
private theorem hPK_v60_1 : pluckerChunk 102 32 32 14 134 15 16 cML_v60 rIL_v60 285 40 86 374523 7568941 = (830823, 27636341) := by decide +kernel
private theorem hPK_v60_2 : pluckerChunk 102 32 32 14 134 15 16 cML_v60 rIL_v60 285 40 46 830823 27636341 = (891028, 32183211) := by decide +kernel
private theorem hPK_v60_3 : pluckerChunk 102 32 32 14 134 15 16 cML_v60 rIL_v60 285 40 6 891028 32183211 = (891028, 32183211) := by decide +kernel
private theorem hPK_v60_4 : pluckerChunk 102 32 32 14 134 15 16 cML_v60 rIL_v60 285 6 0 891028 32183211 = (891028, 32183211) := by decide +kernel
private theorem hPK_v60 : pluckerUGFast 102 32 32 14 134 15 = (891028, 32183211) := by
  apply pluckerUGFast_of_chunk hMF_v60 hsB_v60 hML_v60 hRL_v60
  rw [show 32 + 134 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_v60_0]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_v60_1]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_v60_2]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_v60_3]
  exact hPK_v60_4

theorem entry60_2601 : proved 2601 2750 sheet60 := by
  change skewCheck 2601 2750 279 1 ⟨75, 102, 32, 32, 14, 15, 95⟩ = true
  exact skewCheck_of_vals hTS_v60 hTR_v60 hPK_z60 hPK_v60 (by decide +kernel)

def sheet88 : Device := ⟨⟨65, 89, 26, 26, 9, 4, 122⟩, 8500000, 9⟩

private def cML_z88 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_z88 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171]
private theorem hMF_z88 : cFastB 26 26 9 115 26 26 = 180 := by decide +kernel
private theorem hsB_z88 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem hML_z88 : buildCMid 26 26 9 115 (nmin (89 + 1) 26) 0 = cML_z88 := by decide +kernel
private theorem hRL_z88 : buildRInf 9 180 200 1 = rIL_z88 := by decide +kernel
private theorem hPK_z88_0 : pluckerChunk 89 26 26 9 115 9 13 cML_z88 rIL_z88 180 40 101 0 0 = (261609, 4203348) := by decide +kernel
private theorem hPK_z88_1 : pluckerChunk 89 26 26 9 115 9 13 cML_z88 rIL_z88 180 40 61 261609 4203348 = (481689, 13533707) := by decide +kernel
private theorem hPK_z88_2 : pluckerChunk 89 26 26 9 115 9 13 cML_z88 rIL_z88 180 40 21 481689 13533707 = (493107, 14359063) := by decide +kernel
private theorem hPK_z88_3 : pluckerChunk 89 26 26 9 115 9 13 cML_z88 rIL_z88 180 21 0 493107 14359063 = (493107, 14359063) := by decide +kernel
private theorem hPK_z88 : pluckerUGFast 89 26 26 9 115 9 = (493107, 14359063) := by
  apply pluckerUGFast_of_chunk hMF_z88 hsB_z88 hML_z88 hRL_z88
  rw [show 26 + 115 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_z88_0]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_z88_1]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_z88_2]
  exact hPK_z88_3
private def cML_v88 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_v88 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem hMF_v88 : cFastB 26 26 9 115 26 26 = 180 := by decide +kernel
private theorem hsB_v88 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem hML_v88 : buildCMid 26 26 9 115 (nmin (89 + 1) 26) 0 = cML_v88 := by decide +kernel
private theorem hRL_v88 : buildRInf 4 180 200 1 = rIL_v88 := by decide +kernel
private theorem hTS_v88 : triStatsFast 89 26 26 9 = (13860, 703695, 223515) := by decide +kernel
private theorem hTR_v88_0 : triRankChunk 65 26 26 9 80 10 0 = 253194 := by decide +kernel
private theorem hTR_v88_1 : triRankChunk 65 26 26 9 10 0 253194 = 266009 := by decide +kernel
private theorem hTR_v88 : triRankFastB 65 89 26 26 9 = 266009 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_v88_0]
  exact hTR_v88_1
private theorem hPK_v88_0 : pluckerChunk 89 26 26 9 115 4 13 cML_v88 rIL_v88 180 40 101 0 0 = (285507, 3000405) := by decide +kernel
private theorem hPK_v88_1 : pluckerChunk 89 26 26 9 115 4 13 cML_v88 rIL_v88 180 40 61 285507 3000405 = (554107, 12736405) := by decide +kernel
private theorem hPK_v88_2 : pluckerChunk 89 26 26 9 115 4 13 cML_v88 rIL_v88 180 40 21 554107 12736405 = (583352, 14691452) := by decide +kernel
private theorem hPK_v88_3 : pluckerChunk 89 26 26 9 115 4 13 cML_v88 rIL_v88 180 21 0 583352 14691452 = (583352, 14691452) := by decide +kernel
private theorem hPK_v88 : pluckerUGFast 89 26 26 9 115 4 = (583352, 14691452) := by
  apply pluckerUGFast_of_chunk hMF_v88 hsB_v88 hML_v88 hRL_v88
  rw [show 26 + 115 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_v88_0]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_v88_1]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_v88_2]
  exact hPK_v88_3

theorem entry88_2751 : proved 2751 2900 sheet88 := by
  change skewCheck 2751 2900 8500000 9 ⟨65, 89, 26, 26, 9, 4, 122⟩ = true
  exact skewCheck_of_vals hTS_v88 hTR_v88 hPK_z88 hPK_v88 (by decide +kernel)

def sheet116 : Device := ⟨⟨57, 78, 22, 22, 8, 2, 131⟩, 8500000, 8⟩

private def cML_z116 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_z116 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132]
private theorem hMF_z116 : cFastB 22 22 8 100 22 22 = 135 := by decide +kernel
private theorem hsB_z116 : Nat.sqrt 135 = 11 := by decide +kernel
private theorem hML_z116 : buildCMid 22 22 8 100 (nmin (78 + 1) 22) 0 = cML_z116 := by decide +kernel
private theorem hRL_z116 : buildRInf 8 135 200 1 = rIL_z116 := by decide +kernel
private theorem hPK_z116_0 : pluckerChunk 78 22 22 8 100 8 11 cML_z116 rIL_z116 135 40 82 0 0 = (181471, 2962026) := by decide +kernel
private theorem hPK_z116_1 : pluckerChunk 78 22 22 8 100 8 11 cML_z116 rIL_z116 135 40 42 181471 2962026 = (285276, 7364263) := by decide +kernel
private theorem hPK_z116_2 : pluckerChunk 78 22 22 8 100 8 11 cML_z116 rIL_z116 135 40 2 285276 7364263 = (285455, 7377372) := by decide +kernel
private theorem hPK_z116_3 : pluckerChunk 78 22 22 8 100 8 11 cML_z116 rIL_z116 135 2 0 285455 7377372 = (285455, 7377372) := by decide +kernel
private theorem hPK_z116 : pluckerUGFast 78 22 22 8 100 8 = (285455, 7377372) := by
  apply pluckerUGFast_of_chunk hMF_z116 hsB_z116 hML_z116 hRL_z116
  rw [show 22 + 100 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_z116_0]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_z116_1]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_z116_2]
  exact hPK_z116_3
private def cML_v116 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_v116 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem hMF_v116 : cFastB 22 22 8 100 22 22 = 135 := by decide +kernel
private theorem hsB_v116 : Nat.sqrt 135 = 11 := by decide +kernel
private theorem hML_v116 : buildCMid 22 22 8 100 (nmin (78 + 1) 22) 0 = cML_v116 := by decide +kernel
private theorem hRL_v116 : buildRInf 2 135 200 1 = rIL_v116 := by decide +kernel
private theorem hTS_v116 : triStatsFast 78 22 22 8 = (9180, 406800, 126120) := by decide +kernel
private theorem hTR_v116_0 : triRankChunk 57 22 22 8 79 0 0 = 155745 := by decide +kernel
private theorem hTR_v116 : triRankFastB 57 78 22 22 8 = 155745 := by
  apply triRankFastB_of_chunk
  exact hTR_v116_0
private theorem hPK_v116_0 : pluckerChunk 78 22 22 8 100 2 11 cML_v116 rIL_v116 135 40 82 0 0 = (207124, 1916710) := by decide +kernel
private theorem hPK_v116_1 : pluckerChunk 78 22 22 8 100 2 11 cML_v116 rIL_v116 135 40 42 207124 1916710 = (357280, 7236764) := by decide +kernel
private theorem hPK_v116_2 : pluckerChunk 78 22 22 8 100 2 11 cML_v116 rIL_v116 135 40 2 357280 7236764 = (362964, 7602700) := by decide +kernel
private theorem hPK_v116_3 : pluckerChunk 78 22 22 8 100 2 11 cML_v116 rIL_v116 135 2 0 362964 7602700 = (362964, 7602700) := by decide +kernel
private theorem hPK_v116 : pluckerUGFast 78 22 22 8 100 2 = (362964, 7602700) := by
  apply pluckerUGFast_of_chunk hMF_v116 hsB_v116 hML_v116 hRL_v116
  rw [show 22 + 100 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_v116_0]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_v116_1]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_v116_2]
  exact hPK_v116_3

theorem entry116_2601 : proved 2601 2750 sheet116 := by
  change skewCheck 2601 2750 8500000 8 ⟨57, 78, 22, 22, 8, 2, 131⟩ = true
  exact skewCheck_of_vals hTS_v116 hTR_v116 hPK_z116 hPK_v116 (by decide +kernel)

def sheet144 : Device := ⟨⟨48, 66, 18, 18, 5, 1, 105⟩, 8500000, 5⟩

private def cML_z144 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 69, 74, 78, 81, 83]
private def rIL_z144 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem hMF_z144 : cFastB 18 18 5 84 18 18 = 84 := by decide +kernel
private theorem hsB_z144 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem hML_z144 : buildCMid 18 18 5 84 (nmin (66 + 1) 18) 0 = cML_z144 := by decide +kernel
private theorem hRL_z144 : buildRInf 5 84 200 1 = rIL_z144 := by decide +kernel
private theorem hPK_z144_0 : pluckerChunk 66 18 18 5 84 5 9 cML_z144 rIL_z144 84 40 62 0 0 = (103752, 1522273) := by decide +kernel
private theorem hPK_z144_1 : pluckerChunk 66 18 18 5 84 5 9 cML_z144 rIL_z144 84 40 22 103752 1522273 = (137912, 2876355) := by decide +kernel
private theorem hPK_z144_2 : pluckerChunk 66 18 18 5 84 5 9 cML_z144 rIL_z144 84 22 0 137912 2876355 = (137912, 2876355) := by decide +kernel
private theorem hPK_z144 : pluckerUGFast 66 18 18 5 84 5 = (137912, 2876355) := by
  apply pluckerUGFast_of_chunk hMF_z144 hsB_z144 hML_z144 hRL_z144
  rw [show 18 + 84 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_z144_0]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_z144_1]
  exact hPK_z144_2
private def cML_v144 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 69, 74, 78, 81, 83]
private def rIL_v144 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem hMF_v144 : cFastB 18 18 5 84 18 18 = 84 := by decide +kernel
private theorem hsB_v144 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem hML_v144 : buildCMid 18 18 5 84 (nmin (66 + 1) 18) 0 = cML_v144 := by decide +kernel
private theorem hRL_v144 : buildRInf 1 84 200 1 = rIL_v144 := by decide +kernel
private theorem hTS_v144 : triStatsFast 66 18 18 5 = (4872, 181895, 52388) := by decide +kernel
private theorem hTR_v144_0 : triRankChunk 48 18 18 5 67 0 0 = 69930 := by decide +kernel
private theorem hTR_v144 : triRankFastB 48 66 18 18 5 = 69930 := by
  apply triRankFastB_of_chunk
  exact hTR_v144_0
private theorem hPK_v144_0 : pluckerChunk 66 18 18 5 84 1 9 cML_v144 rIL_v144 84 40 62 0 0 = (117022, 1122703) := by decide +kernel
private theorem hPK_v144_1 : pluckerChunk 66 18 18 5 84 1 9 cML_v144 rIL_v144 84 40 22 117022 1122703 = (168621, 2937339) := by decide +kernel
private theorem hPK_v144_2 : pluckerChunk 66 18 18 5 84 1 9 cML_v144 rIL_v144 84 22 0 168621 2937339 = (168621, 2937339) := by decide +kernel
private theorem hPK_v144 : pluckerUGFast 66 18 18 5 84 1 = (168621, 2937339) := by
  apply pluckerUGFast_of_chunk hMF_v144 hsB_v144 hML_v144 hRL_v144
  rw [show 18 + 84 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_v144_0]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_v144_1]
  exact hPK_v144_2

theorem entry144_3201 : proved 3201 3429 sheet144 := by
  change skewCheck 3201 3429 8500000 5 ⟨48, 66, 18, 18, 5, 1, 105⟩ = true
  exact skewCheck_of_vals hTS_v144 hTR_v144 hPK_z144 hPK_v144 (by decide +kernel)

def sheet172 : Device := ⟨⟨41, 56, 17, 17, 7, 4, 63⟩, 229, 0⟩

private def cML_z172 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_z172 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem hMF_z172 : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem hsB_z172 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_z172 : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_z172 := by decide +kernel
private theorem hRL_z172 : buildRInf 0 88 200 1 = rIL_z172 := by decide +kernel
private theorem hPK_z172_0 : pluckerChunk 56 17 17 7 73 0 9 cML_z172 rIL_z172 88 40 50 0 0 = (102722, 795086) := by decide +kernel
private theorem hPK_z172_1 : pluckerChunk 56 17 17 7 73 0 9 cML_z172 rIL_z172 88 40 10 102722 795086 = (136925, 1836410) := by decide +kernel
private theorem hPK_z172_2 : pluckerChunk 56 17 17 7 73 0 9 cML_z172 rIL_z172 88 10 0 136925 1836410 = (136925, 1836410) := by decide +kernel
private theorem hPK_z172 : pluckerUGFast 56 17 17 7 73 0 = (136925, 1836410) := by
  apply pluckerUGFast_of_chunk hMF_z172 hsB_z172 hML_z172 hRL_z172
  rw [show 17 + 73 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_z172_0]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_z172_1]
  exact hPK_z172_2
private def cML_v172 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_v172 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80]
private theorem hMF_v172 : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem hsB_v172 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_v172 : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_v172 := by decide +kernel
private theorem hRL_v172 : buildRInf 4 88 200 1 = rIL_v172 := by decide +kernel
private theorem hTS_v172 : triStatsFast 56 17 17 7 = (4268, 136972, 45800) := by decide +kernel
private theorem hTR_v172_0 : triRankChunk 41 17 17 7 57 0 0 = 51847 := by decide +kernel
private theorem hTR_v172 : triRankFastB 41 56 17 17 7 = 51847 := by
  apply triRankFastB_of_chunk
  exact hTR_v172_0
private theorem hPK_v172_0 : pluckerChunk 56 17 17 7 73 4 9 cML_v172 rIL_v172 88 40 50 0 0 = (86964, 1152454) := by decide +kernel
private theorem hPK_v172_1 : pluckerChunk 56 17 17 7 73 4 9 cML_v172 rIL_v172 88 40 10 86964 1152454 = (104814, 1791608) := by decide +kernel
private theorem hPK_v172_2 : pluckerChunk 56 17 17 7 73 4 9 cML_v172 rIL_v172 88 10 0 104814 1791608 = (104814, 1791608) := by decide +kernel
private theorem hPK_v172 : pluckerUGFast 56 17 17 7 73 4 = (104814, 1791608) := by
  apply pluckerUGFast_of_chunk hMF_v172 hsB_v172 hML_v172 hRL_v172
  rw [show 17 + 73 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_v172_0]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_v172_1]
  exact hPK_v172_2

theorem entry172_3201 : proved 3201 3429 sheet172 := by
  change skewCheck 3201 3429 229 0 ⟨41, 56, 17, 17, 7, 4, 63⟩ = true
  exact skewCheck_of_vals hTS_v172 hTR_v172 hPK_z172 hPK_v172 (by decide +kernel)

def sheet200 : Device := ⟨⟨35, 48, 14, 14, 6, 0, 73⟩, 89, 0⟩

private def cML_z200 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_z200 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem hMF_z200 : cFastB 14 14 6 62 14 14 = 63 := by decide +kernel
private theorem hsB_z200 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_z200 : buildCMid 14 14 6 62 (nmin (48 + 1) 14) 0 = cML_z200 := by decide +kernel
private theorem hRL_z200 : buildRInf 0 63 200 1 = rIL_z200 := by decide +kernel
private theorem hPK_z200_0 : pluckerChunk 48 14 14 6 62 0 7 cML_z200 rIL_z200 63 40 36 0 0 = (62230, 537177) := by decide +kernel
private theorem hPK_z200_1 : pluckerChunk 48 14 14 6 62 0 7 cML_z200 rIL_z200 63 36 0 62230 537177 = (72429, 849039) := by decide +kernel
private theorem hPK_z200 : pluckerUGFast 48 14 14 6 62 0 = (72429, 849039) := by
  apply pluckerUGFast_of_chunk hMF_z200 hsB_z200 hML_z200 hRL_z200
  rw [show 14 + 62 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_z200_0]
  exact hPK_z200_1
private def cML_v200 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_v200 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem hMF_v200 : cFastB 14 14 6 62 14 14 = 63 := by decide +kernel
private theorem hsB_v200 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_v200 : buildCMid 14 14 6 62 (nmin (48 + 1) 14) 0 = cML_v200 := by decide +kernel
private theorem hRL_v200 : buildRInf 0 63 200 1 = rIL_v200 := by decide +kernel
private theorem hTS_v200 : triStatsFast 48 14 14 6 = (2646, 72429, 23436) := by decide +kernel
private theorem hTR_v200_0 : triRankChunk 35 14 14 6 49 0 0 = 27566 := by decide +kernel
private theorem hTR_v200 : triRankFastB 35 48 14 14 6 = 27566 := by
  apply triRankFastB_of_chunk
  exact hTR_v200_0
private theorem hPK_v200_0 : pluckerChunk 48 14 14 6 62 0 7 cML_v200 rIL_v200 63 40 36 0 0 = (62230, 537177) := by decide +kernel
private theorem hPK_v200_1 : pluckerChunk 48 14 14 6 62 0 7 cML_v200 rIL_v200 63 36 0 62230 537177 = (72429, 849039) := by decide +kernel
private theorem hPK_v200 : pluckerUGFast 48 14 14 6 62 0 = (72429, 849039) := by
  apply pluckerUGFast_of_chunk hMF_v200 hsB_v200 hML_v200 hRL_v200
  rw [show 14 + 62 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_v200_0]
  exact hPK_v200_1

theorem entry200_2751 : proved 2751 2900 sheet200 := by
  change skewCheck 2751 2900 89 0 ⟨35, 48, 14, 14, 6, 0, 73⟩ = true
  exact skewCheck_of_vals hTS_v200 hTR_v200 hPK_z200 hPK_v200 (by decide +kernel)

def sheet228 : Device := ⟨⟨29, 39, 11, 11, 4, 0, 127⟩, 319, 0⟩

private def cML_z228 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_z228 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem hMF_z228 : cFastB 11 11 4 50 11 11 = 40 := by decide +kernel
private theorem hsB_z228 : Nat.sqrt 40 = 6 := by decide +kernel
private theorem hML_z228 : buildCMid 11 11 4 50 (nmin (39 + 1) 11) 0 = cML_z228 := by decide +kernel
private theorem hRL_z228 : buildRInf 0 40 200 1 = rIL_z228 := by decide +kernel
private theorem hPK_z228_0 : pluckerChunk 39 11 11 4 50 0 6 cML_z228 rIL_z228 40 40 21 0 0 = (29517, 267308) := by decide +kernel
private theorem hPK_z228_1 : pluckerChunk 39 11 11 4 50 0 6 cML_z228 rIL_z228 40 21 0 29517 267308 = (30527, 298317) := by decide +kernel
private theorem hPK_z228 : pluckerUGFast 39 11 11 4 50 0 = (30527, 298317) := by
  apply pluckerUGFast_of_chunk hMF_z228 hsB_z228 hML_z228 hRL_z228
  rw [show 11 + 50 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_z228_0]
  exact hPK_z228_1
private def cML_v228 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_v228 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem hMF_v228 : cFastB 11 11 4 50 11 11 = 40 := by decide +kernel
private theorem hsB_v228 : Nat.sqrt 40 = 6 := by decide +kernel
private theorem hML_v228 : buildCMid 11 11 4 50 (nmin (39 + 1) 11) 0 = cML_v228 := by decide +kernel
private theorem hRL_v228 : buildRInf 0 40 200 1 = rIL_v228 := by decide +kernel
private theorem hTS_v228 : triStatsFast 39 11 11 4 = (1380, 30560, 9370) := by decide +kernel
private theorem hTR_v228_0 : triRankChunk 29 11 11 4 40 0 0 = 12350 := by decide +kernel
private theorem hTR_v228 : triRankFastB 29 39 11 11 4 = 12350 := by
  apply triRankFastB_of_chunk
  exact hTR_v228_0
private theorem hPK_v228_0 : pluckerChunk 39 11 11 4 50 0 6 cML_v228 rIL_v228 40 40 21 0 0 = (29517, 267308) := by decide +kernel
private theorem hPK_v228_1 : pluckerChunk 39 11 11 4 50 0 6 cML_v228 rIL_v228 40 21 0 29517 267308 = (30527, 298317) := by decide +kernel
private theorem hPK_v228 : pluckerUGFast 39 11 11 4 50 0 = (30527, 298317) := by
  apply pluckerUGFast_of_chunk hMF_v228 hsB_v228 hML_v228 hRL_v228
  rw [show 11 + 50 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_v228_0]
  exact hPK_v228_1

theorem entry228_2901 : proved 2901 3200 sheet228 := by
  change skewCheck 2901 3200 319 0 ⟨29, 39, 11, 11, 4, 0, 127⟩ = true
  exact skewCheck_of_vals hTS_v228 hTR_v228 hPK_z228 hPK_v228 (by decide +kernel)


end Koala7039.Projection.Cases
