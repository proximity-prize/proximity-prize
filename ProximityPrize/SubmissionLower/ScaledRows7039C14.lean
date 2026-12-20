import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet14 : Device := ⟨⟨110, 151, 43, 43, 18, 25, 341⟩, 25000000, 18⟩

private def cML_z14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 341, 358, 374, 389, 403, 416, 428, 439, 449, 458, 466, 473, 479, 484, 488, 491, 493]
private def rIL_z14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479]
private theorem hMF_z14 : cFastB 43 43 18 194 43 43 = 494 := by decide +kernel
private theorem hsB_z14 : Nat.sqrt 494 = 22 := by decide +kernel
private theorem hML_z14 : buildCMid 43 43 18 194 (nmin (151 + 1) 43) 0 = cML_z14 := by decide +kernel
private theorem hRL_z14 : buildRInf 18 494 200 1 = rIL_z14 := by decide +kernel
private theorem hPK_z14_0 : pluckerChunk 151 43 43 18 194 18 22 cML_z14 rIL_z14 494 40 197 0 0 = (686640, 15130161) := by decide +kernel
private theorem hPK_z14_1 : pluckerChunk 151 43 43 18 194 18 22 cML_z14 rIL_z14 494 40 157 686640 15130161 = (2456562, 84701376) := by decide +kernel
private theorem hPK_z14_2 : pluckerChunk 151 43 43 18 194 18 22 cML_z14 rIL_z14 494 40 117 2456562 84701376 = (3449482, 162218236) := by decide +kernel
private theorem hPK_z14_3 : pluckerChunk 151 43 43 18 194 18 22 cML_z14 rIL_z14 494 40 77 3449482 162218236 = (3685007, 188732067) := by decide +kernel
private theorem hPK_z14_4 : pluckerChunk 151 43 43 18 194 18 22 cML_z14 rIL_z14 494 40 37 3685007 188732067 = (3685007, 188732067) := by decide +kernel
private theorem hPK_z14_5 : pluckerChunk 151 43 43 18 194 18 22 cML_z14 rIL_z14 494 37 0 3685007 188732067 = (3685007, 188732067) := by decide +kernel
private theorem hPK_z14 : pluckerUGFast 151 43 43 18 194 18 = (3685007, 188732067) := by
  apply pluckerUGFast_of_chunk hMF_z14 hsB_z14 hML_z14 hRL_z14
  rw [show 43 + 194 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_z14_0]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_z14_1]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_z14_2]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_z14_3]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_z14_4]
  exact hPK_z14_5
private def cML_v14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 341, 358, 374, 389, 403, 416, 428, 439, 449, 458, 466, 473, 479, 484, 488, 491, 493]
private def rIL_v14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469]
private theorem hMF_v14 : cFastB 43 43 18 194 43 43 = 494 := by decide +kernel
private theorem hsB_v14 : Nat.sqrt 494 = 22 := by decide +kernel
private theorem hML_v14 : buildCMid 43 43 18 194 (nmin (151 + 1) 43) 0 = cML_v14 := by decide +kernel
private theorem hRL_v14 : buildRInf 25 494 200 1 = rIL_v14 := by decide +kernel
private theorem hTS_v14 : triStatsFast 151 43 43 18 = (64467, 5538975, 1774866) := by decide +kernel
private theorem hTR_v14_0 : triRankChunk 110 43 43 18 80 72 0 = 470057 := by decide +kernel
private theorem hTR_v14_1 : triRankChunk 110 43 43 18 72 0 470057 = 2081753 := by decide +kernel
private theorem hTR_v14 : triRankFastB 110 151 43 43 18 = 2081753 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_v14_0]
  exact hTR_v14_1
private theorem hPK_v14_0 : pluckerChunk 151 43 43 18 194 25 22 cML_v14 rIL_v14 494 40 197 0 0 = (645011, 18730324) := by decide +kernel
private theorem hPK_v14_1 : pluckerChunk 151 43 43 18 194 25 22 cML_v14 rIL_v14 494 40 157 645011 18730324 = (2274929, 94256596) := by decide +kernel
private theorem hPK_v14_2 : pluckerChunk 151 43 43 18 194 25 22 cML_v14 rIL_v14 494 40 117 2274929 94256596 = (3126689, 166550896) := by decide +kernel
private theorem hPK_v14_3 : pluckerChunk 151 43 43 18 194 25 22 cML_v14 rIL_v14 494 40 77 3126689 166550896 = (3267570, 183166113) := by decide +kernel
private theorem hPK_v14_4 : pluckerChunk 151 43 43 18 194 25 22 cML_v14 rIL_v14 494 40 37 3267570 183166113 = (3267570, 183166113) := by decide +kernel
private theorem hPK_v14_5 : pluckerChunk 151 43 43 18 194 25 22 cML_v14 rIL_v14 494 37 0 3267570 183166113 = (3267570, 183166113) := by decide +kernel
private theorem hPK_v14 : pluckerUGFast 151 43 43 18 194 25 = (3267570, 183166113) := by
  apply pluckerUGFast_of_chunk hMF_v14 hsB_v14 hML_v14 hRL_v14
  rw [show 43 + 194 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_v14_0]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_v14_1]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_v14_2]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_v14_3]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_v14_4]
  exact hPK_v14_5

theorem entry14_2601 : proved 2601 2750 sheet14 := by
  change skewCheck 2601 2750 25000000 18 ⟨110, 151, 43, 43, 18, 25, 341⟩ = true
  exact skewCheck_of_vals hTS_v14 hTR_v14 hPK_z14 hPK_v14 (by decide +kernel)

def sheet42 : Device := ⟨⟨79, 108, 32, 32, 13, 22, 310⟩, 279, 1⟩

private def cML_z42 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_z42 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem hMF_z42 : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem hsB_z42 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_z42 : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_z42 := by decide +kernel
private theorem hRL_z42 : buildRInf 1 280 200 1 = rIL_z42 := by decide +kernel
private theorem hPK_z42_0 : pluckerChunk 108 32 32 13 140 1 16 cML_z42 rIL_z42 280 40 132 0 0 = (482287, 2672788) := by decide +kernel
private theorem hPK_z42_1 : pluckerChunk 108 32 32 13 140 1 16 cML_z42 rIL_z42 280 40 92 482287 2672788 = (1223945, 21161159) := by decide +kernel
private theorem hPK_z42_2 : pluckerChunk 108 32 32 13 140 1 16 cML_z42 rIL_z42 280 40 52 1223945 21161159 = (1523615, 39513787) := by decide +kernel
private theorem hPK_z42_3 : pluckerChunk 108 32 32 13 140 1 16 cML_z42 rIL_z42 280 40 12 1523615 39513787 = (1537010, 40730395) := by decide +kernel
private theorem hPK_z42_4 : pluckerChunk 108 32 32 13 140 1 16 cML_z42 rIL_z42 280 12 0 1537010 40730395 = (1537010, 40730395) := by decide +kernel
private theorem hPK_z42 : pluckerUGFast 108 32 32 13 140 1 = (1537010, 40730395) := by
  apply pluckerUGFast_of_chunk hMF_z42 hsB_z42 hML_z42 hRL_z42
  rw [show 32 + 140 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_z42_0]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_z42_1]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_z42_2]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_z42_3]
  exact hPK_z42_4
private def cML_v42 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_v42 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem hMF_v42 : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem hsB_v42 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_v42 : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_v42 := by decide +kernel
private theorem hRL_v42 : buildRInf 22 280 200 1 = rIL_v42 := by decide +kernel
private theorem hTS_v42 : triStatsFast 108 32 32 13 = (26040, 1607550, 529725) := by decide +kernel
private theorem hTR_v42_0 : triRankChunk 79 32 32 13 80 29 0 = 390136 := by decide +kernel
private theorem hTR_v42_1 : triRankChunk 79 32 32 13 29 0 390136 = 605041 := by decide +kernel
private theorem hTR_v42 : triRankFastB 79 108 32 32 13 = 605041 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_v42_0]
  exact hTR_v42_1
private theorem hPK_v42_0 : pluckerChunk 108 32 32 13 140 22 16 cML_v42 rIL_v42 280 40 132 0 0 = (365495, 9966374) := by decide +kernel
private theorem hPK_v42_1 : pluckerChunk 108 32 32 13 140 22 16 cML_v42 rIL_v42 280 40 92 365495 9966374 = (800895, 32198774) := by decide +kernel
private theorem hPK_v42_2 : pluckerChunk 108 32 32 13 140 22 16 cML_v42 rIL_v42 280 40 52 800895 32198774 = (853665, 36548981) := by decide +kernel
private theorem hPK_v42_3 : pluckerChunk 108 32 32 13 140 22 16 cML_v42 rIL_v42 280 40 12 853665 36548981 = (853665, 36548981) := by decide +kernel
private theorem hPK_v42_4 : pluckerChunk 108 32 32 13 140 22 16 cML_v42 rIL_v42 280 12 0 853665 36548981 = (853665, 36548981) := by decide +kernel
private theorem hPK_v42 : pluckerUGFast 108 32 32 13 140 22 = (853665, 36548981) := by
  apply pluckerUGFast_of_chunk hMF_v42 hsB_v42 hML_v42 hRL_v42
  rw [show 32 + 140 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_v42_0]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_v42_1]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_v42_2]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_v42_3]
  exact hPK_v42_4

theorem entry42_2031 : proved 2031 2340 sheet42 := by
  change skewCheck 2031 2340 279 1 ⟨79, 108, 32, 32, 13, 22, 310⟩ = true
  exact skewCheck_of_vals hTS_v42 hTR_v42 hPK_z42 hPK_v42 (by decide +kernel)

def sheet70 : Device := ⟨⟨73, 99, 31, 31, 13, 10, 98⟩, 179, 2⟩

private def cML_z70 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_z70 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263]
private theorem hMF_z70 : cFastB 31 31 13 130 31 31 = 266 := by decide +kernel
private theorem hsB_z70 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem hML_z70 : buildCMid 31 31 13 130 (nmin (99 + 1) 31) 0 = cML_z70 := by decide +kernel
private theorem hRL_z70 : buildRInf 2 266 200 1 = rIL_z70 := by decide +kernel
private theorem hPK_z70_0 : pluckerChunk 99 31 31 13 130 2 16 cML_z70 rIL_z70 266 40 121 0 0 = (419809, 2839520) := by decide +kernel
private theorem hPK_z70_1 : pluckerChunk 99 31 31 13 130 2 16 cML_z70 rIL_z70 266 40 81 419809 2839520 = (1000058, 18859229) := by decide +kernel
private theorem hPK_z70_2 : pluckerChunk 99 31 31 13 130 2 16 cML_z70 rIL_z70 266 40 41 1000058 18859229 = (1166993, 29221129) := by decide +kernel
private theorem hPK_z70_3 : pluckerChunk 99 31 31 13 130 2 16 cML_z70 rIL_z70 266 40 1 1166993 29221129 = (1167354, 29254706) := by decide +kernel
private theorem hPK_z70_4 : pluckerChunk 99 31 31 13 130 2 16 cML_z70 rIL_z70 266 1 0 1167354 29254706 = (1167354, 29254706) := by decide +kernel
private theorem hPK_z70 : pluckerUGFast 99 31 31 13 130 2 = (1167354, 29254706) := by
  apply pluckerUGFast_of_chunk hMF_z70 hsB_z70 hML_z70 hRL_z70
  rw [show 31 + 130 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_z70_0]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_z70_1]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_z70_2]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_z70_3]
  exact hPK_z70_4
private def cML_v70 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_v70 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255]
private theorem hMF_v70 : cFastB 31 31 13 130 31 31 = 266 := by decide +kernel
private theorem hsB_v70 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem hML_v70 : buildCMid 31 31 13 130 (nmin (99 + 1) 31) 0 = cML_v70 := by decide +kernel
private theorem hRL_v70 : buildRInf 10 266 200 1 = rIL_v70 := by decide +kernel
private theorem hTS_v70 : triStatsFast 99 31 31 13 = (22477, 1280657, 443744) := by decide +kernel
private theorem hTR_v70_0 : triRankChunk 73 31 31 13 80 20 0 = 396247 := by decide +kernel
private theorem hTR_v70_1 : triRankChunk 73 31 31 13 20 0 396247 = 483574 := by decide +kernel
private theorem hTR_v70 : triRankFastB 73 99 31 31 13 = 483574 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_v70_0]
  exact hTR_v70_1
private theorem hPK_v70_0 : pluckerChunk 99 31 31 13 130 10 16 cML_v70 rIL_v70 266 40 121 0 0 = (374220, 5756103) := by decide +kernel
private theorem hPK_v70_1 : pluckerChunk 99 31 31 13 130 10 16 cML_v70 rIL_v70 266 40 81 374220 5756103 = (821300, 23447923) := by decide +kernel
private theorem hPK_v70_2 : pluckerChunk 99 31 31 13 130 10 16 cML_v70 rIL_v70 266 40 41 821300 23447923 = (888970, 28281203) := by decide +kernel
private theorem hPK_v70_3 : pluckerChunk 99 31 31 13 130 10 16 cML_v70 rIL_v70 266 40 1 888970 28281203 = (888970, 28281203) := by decide +kernel
private theorem hPK_v70_4 : pluckerChunk 99 31 31 13 130 10 16 cML_v70 rIL_v70 266 1 0 888970 28281203 = (888970, 28281203) := by decide +kernel
private theorem hPK_v70 : pluckerUGFast 99 31 31 13 130 10 = (888970, 28281203) := by
  apply pluckerUGFast_of_chunk hMF_v70 hsB_v70 hML_v70 hRL_v70
  rw [show 31 + 130 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_v70_0]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_v70_1]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_v70_2]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_v70_3]
  exact hPK_v70_4

theorem entry70_2751 : proved 2751 2900 sheet70 := by
  change skewCheck 2751 2900 179 2 ⟨73, 99, 31, 31, 13, 10, 98⟩ = true
  exact skewCheck_of_vals hTS_v70 hTR_v70 hPK_z70 hPK_v70 (by decide +kernel)

def sheet98 : Device := ⟨⟨62, 85, 24, 24, 9, 16, 247⟩, 279, 1⟩

private def cML_z98 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_z98 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153]
private theorem hMF_z98 : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem hsB_z98 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem hML_z98 : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_z98 := by decide +kernel
private theorem hRL_z98 : buildRInf 1 160 200 1 = rIL_z98 := by decide +kernel
private theorem hPK_z98_0 : pluckerChunk 85 24 24 9 109 1 12 cML_z98 rIL_z98 160 40 93 0 0 = (265959, 1917151) := by decide +kernel
private theorem hPK_z98_1 : pluckerChunk 85 24 24 9 109 1 12 cML_z98 rIL_z98 160 40 53 265959 1917151 = (511168, 9805169) := by decide +kernel
private theorem hPK_z98_2 : pluckerChunk 85 24 24 9 109 1 12 cML_z98 rIL_z98 160 40 13 511168 9805169 = (540620, 11651825) := by decide +kernel
private theorem hPK_z98_3 : pluckerChunk 85 24 24 9 109 1 12 cML_z98 rIL_z98 160 13 0 540620 11651825 = (540620, 11651825) := by decide +kernel
private theorem hPK_z98 : pluckerUGFast 85 24 24 9 109 1 = (540620, 11651825) := by
  apply pluckerUGFast_of_chunk hMF_z98 hsB_z98 hML_z98 hRL_z98
  rw [show 24 + 109 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_z98_0]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_z98_1]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_z98_2]
  exact hPK_z98_3
private def cML_v98 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_v98 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem hMF_v98 : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem hsB_v98 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem hML_v98 : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_v98 := by decide +kernel
private theorem hRL_v98 : buildRInf 16 160 200 1 = rIL_v98 := by decide +kernel
private theorem hTS_v98 : triStatsFast 85 24 24 9 = (11840, 571880, 178430) := by decide +kernel
private theorem hTR_v98_0 : triRankChunk 62 24 24 9 80 6 0 = 214353 := by decide +kernel
private theorem hTR_v98_1 : triRankChunk 62 24 24 9 6 0 214353 = 217615 := by decide +kernel
private theorem hTR_v98 : triRankFastB 62 85 24 24 9 = 217615 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_v98_0]
  exact hTR_v98_1
private theorem hPK_v98_0 : pluckerChunk 85 24 24 9 109 16 12 cML_v98 rIL_v98 160 40 93 0 0 = (199845, 4732680) := by decide +kernel
private theorem hPK_v98_1 : pluckerChunk 85 24 24 9 109 16 12 cML_v98 rIL_v98 160 40 53 199845 4732680 = (320640, 10624439) := by decide +kernel
private theorem hPK_v98_2 : pluckerChunk 85 24 24 9 109 16 12 cML_v98 rIL_v98 160 40 13 320640 10624439 = (320797, 10637052) := by decide +kernel
private theorem hPK_v98_3 : pluckerChunk 85 24 24 9 109 16 12 cML_v98 rIL_v98 160 13 0 320797 10637052 = (320797, 10637052) := by decide +kernel
private theorem hPK_v98 : pluckerUGFast 85 24 24 9 109 16 = (320797, 10637052) := by
  apply pluckerUGFast_of_chunk hMF_v98 hsB_v98 hML_v98 hRL_v98
  rw [show 24 + 109 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_v98_0]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_v98_1]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_v98_2]
  exact hPK_v98_3

theorem entry98_2901 : proved 2901 3200 sheet98 := by
  change skewCheck 2901 3200 279 1 ⟨62, 85, 24, 24, 9, 16, 247⟩ = true
  exact skewCheck_of_vals hTS_v98 hTR_v98 hPK_z98 hPK_v98 (by decide +kernel)

def sheet126 : Device := ⟨⟨55, 75, 23, 23, 9, 6, 94⟩, 179, 1⟩

private def cML_z126 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_z126 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141]
private theorem hMF_z126 : cFastB 23 23 9 98 23 23 = 150 := by decide +kernel
private theorem hsB_z126 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem hML_z126 : buildCMid 23 23 9 98 (nmin (75 + 1) 23) 0 = cML_z126 := by decide +kernel
private theorem hRL_z126 : buildRInf 1 150 200 1 = rIL_z126 := by decide +kernel
private theorem hPK_z126_0 : pluckerChunk 75 23 23 9 98 1 12 cML_z126 rIL_z126 150 40 81 0 0 = (217706, 1614909) := by decide +kernel
private theorem hPK_z126_1 : pluckerChunk 75 23 23 9 98 1 12 cML_z126 rIL_z126 150 40 41 217706 1614909 = (384527, 6929052) := by decide +kernel
private theorem hPK_z126_2 : pluckerChunk 75 23 23 9 98 1 12 cML_z126 rIL_z126 150 40 1 384527 6929052 = (391291, 7339971) := by decide +kernel
private theorem hPK_z126_3 : pluckerChunk 75 23 23 9 98 1 12 cML_z126 rIL_z126 150 1 0 391291 7339971 = (391291, 7339971) := by decide +kernel
private theorem hPK_z126 : pluckerUGFast 75 23 23 9 98 1 = (391291, 7339971) := by
  apply pluckerUGFast_of_chunk hMF_z126 hsB_z126 hML_z126 hRL_z126
  rw [show 23 + 98 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_z126_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_z126_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_z126_2]
  exact hPK_z126_3
private def cML_v126 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_v126 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147]
private theorem hMF_v126 : cFastB 23 23 9 98 23 23 = 150 := by decide +kernel
private theorem hsB_v126 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem hML_v126 : buildCMid 23 23 9 98 (nmin (75 + 1) 23) 0 = cML_v126 := by decide +kernel
private theorem hRL_v126 : buildRInf 6 150 200 1 = rIL_v126 := by decide +kernel
private theorem hTS_v126 : triStatsFast 75 23 23 9 = (9675, 416425, 140120) := by decide +kernel
private theorem hTR_v126_0 : triRankChunk 55 23 23 9 76 0 0 = 156921 := by decide +kernel
private theorem hTR_v126 : triRankFastB 55 75 23 23 9 = 156921 := by
  apply triRankFastB_of_chunk
  exact hTR_v126_0
private theorem hPK_v126_0 : pluckerChunk 75 23 23 9 98 6 12 cML_v126 rIL_v126 150 40 81 0 0 = (193057, 2638984) := by decide +kernel
private theorem hPK_v126_1 : pluckerChunk 75 23 23 9 98 6 12 cML_v126 rIL_v126 150 40 41 193057 2638984 = (308597, 7131840) := by decide +kernel
private theorem hPK_v126_2 : pluckerChunk 75 23 23 9 98 6 12 cML_v126 rIL_v126 150 40 1 308597 7131840 = (308918, 7154073) := by decide +kernel
private theorem hPK_v126_3 : pluckerChunk 75 23 23 9 98 6 12 cML_v126 rIL_v126 150 1 0 308918 7154073 = (308918, 7154073) := by decide +kernel
private theorem hPK_v126 : pluckerUGFast 75 23 23 9 98 6 = (308918, 7154073) := by
  apply pluckerUGFast_of_chunk hMF_v126 hsB_v126 hML_v126 hRL_v126
  rw [show 23 + 98 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_v126_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_v126_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_v126_2]
  exact hPK_v126_3

theorem entry126_2751 : proved 2751 2900 sheet126 := by
  change skewCheck 2751 2900 179 1 ⟨55, 75, 23, 23, 9, 6, 94⟩ = true
  exact skewCheck_of_vals hTS_v126 hTR_v126 hPK_z126 hPK_v126 (by decide +kernel)

def sheet154 : Device := ⟨⟨46, 63, 19, 19, 7, 2, 89⟩, 179, 1⟩

private def cML_z154 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_z154 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem hMF_z154 : cFastB 19 19 7 82 19 19 = 104 := by decide +kernel
private theorem hsB_z154 : Nat.sqrt 104 = 10 := by decide +kernel
private theorem hML_z154 : buildCMid 19 19 7 82 (nmin (63 + 1) 19) 0 = cML_z154 := by decide +kernel
private theorem hRL_z154 : buildRInf 1 104 200 1 = rIL_z154 := by decide +kernel
private theorem hPK_z154_0 : pluckerChunk 63 19 19 7 82 1 10 cML_z154 rIL_z154 104 40 61 0 0 = (131914, 1158482) := by decide +kernel
private theorem hPK_z154_1 : pluckerChunk 63 19 19 7 82 1 10 cML_z154 rIL_z154 104 40 21 131914 1158482 = (190095, 3064835) := by decide +kernel
private theorem hPK_z154_2 : pluckerChunk 63 19 19 7 82 1 10 cML_z154 rIL_z154 104 21 0 190095 3064835 = (190095, 3064835) := by decide +kernel
private theorem hPK_z154 : pluckerUGFast 63 19 19 7 82 1 = (190095, 3064835) := by
  apply pluckerUGFast_of_chunk hMF_z154 hsB_z154 hML_z154 hRL_z154
  rw [show 19 + 82 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_z154_0]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_z154_1]
  exact hPK_z154_2
private def cML_v154 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_v154 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem hMF_v154 : cFastB 19 19 7 82 19 19 = 104 := by decide +kernel
private theorem hsB_v154 : Nat.sqrt 104 = 10 := by decide +kernel
private theorem hML_v154 : buildCMid 19 19 7 82 (nmin (63 + 1) 19) 0 = cML_v154 := by decide +kernel
private theorem hRL_v154 : buildRInf 2 104 200 1 = rIL_v154 := by decide +kernel
private theorem hTS_v154 : triStatsFast 63 19 19 7 = (5668, 204464, 67104) := by decide +kernel
private theorem hTR_v154_0 : triRankChunk 46 19 19 7 64 0 0 = 76935 := by decide +kernel
private theorem hTR_v154 : triRankFastB 46 63 19 19 7 = 76935 := by
  apply triRankFastB_of_chunk
  exact hTR_v154_0
private theorem hPK_v154_0 : pluckerChunk 63 19 19 7 82 2 10 cML_v154 rIL_v154 104 40 61 0 0 = (127363, 1301439) := by decide +kernel
private theorem hPK_v154_1 : pluckerChunk 63 19 19 7 82 2 10 cML_v154 rIL_v154 104 40 21 127363 1301439 = (178453, 3049153) := by decide +kernel
private theorem hPK_v154_2 : pluckerChunk 63 19 19 7 82 2 10 cML_v154 rIL_v154 104 21 0 178453 3049153 = (178453, 3049153) := by decide +kernel
private theorem hPK_v154 : pluckerUGFast 63 19 19 7 82 2 = (178453, 3049153) := by
  apply pluckerUGFast_of_chunk hMF_v154 hsB_v154 hML_v154 hRL_v154
  rw [show 19 + 82 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_v154_0]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_v154_1]
  exact hPK_v154_2

theorem entry154_2601 : proved 2601 2750 sheet154 := by
  change skewCheck 2601 2750 179 1 ⟨46, 63, 19, 19, 7, 2, 89⟩ = true
  exact skewCheck_of_vals hTS_v154 hTR_v154 hPK_z154 hPK_v154 (by decide +kernel)

def sheet182 : Device := ⟨⟨38, 52, 15, 15, 6, 1, 58⟩, 89, 0⟩

private def cML_z182 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_z182 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem hMF_z182 : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem hsB_z182 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_z182 : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_z182 := by decide +kernel
private theorem hRL_z182 : buildRInf 0 70 200 1 = rIL_z182 := by decide +kernel
private theorem hPK_z182_0 : pluckerChunk 52 15 15 6 67 0 8 cML_z182 rIL_z182 70 40 42 0 0 = (76521, 645833) := by decide +kernel
private theorem hPK_z182_1 : pluckerChunk 52 15 15 6 67 0 8 cML_z182 rIL_z182 70 40 2 76521 645833 = (94281, 1196578) := by decide +kernel
private theorem hPK_z182_2 : pluckerChunk 52 15 15 6 67 0 8 cML_z182 rIL_z182 70 2 0 94281 1196578 = (94281, 1196578) := by decide +kernel
private theorem hPK_z182 : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := by
  apply pluckerUGFast_of_chunk hMF_z182 hsB_z182 hML_z182 hRL_z182
  rw [show 15 + 67 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_z182_0]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_z182_1]
  exact hPK_z182_2
private def cML_v182 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_v182 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_v182 : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem hsB_v182 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_v182 : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_v182 := by decide +kernel
private theorem hRL_v182 : buildRInf 1 70 200 1 = rIL_v182 := by decide +kernel
private theorem hTS_v182 : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := by decide +kernel
private theorem hTR_v182_0 : triRankChunk 38 15 15 6 53 0 0 = 36134 := by decide +kernel
private theorem hTR_v182 : triRankFastB 38 52 15 15 6 = 36134 := by
  apply triRankFastB_of_chunk
  exact hTR_v182_0
private theorem hPK_v182_0 : pluckerChunk 52 15 15 6 67 1 8 cML_v182 rIL_v182 70 40 42 0 0 = (72541, 728160) := by decide +kernel
private theorem hPK_v182_1 : pluckerChunk 52 15 15 6 67 1 8 cML_v182 rIL_v182 70 40 2 72541 728160 = (86716, 1191345) := by decide +kernel
private theorem hPK_v182_2 : pluckerChunk 52 15 15 6 67 1 8 cML_v182 rIL_v182 70 2 0 86716 1191345 = (86716, 1191345) := by decide +kernel
private theorem hPK_v182 : pluckerUGFast 52 15 15 6 67 1 = (86716, 1191345) := by
  apply pluckerUGFast_of_chunk hMF_v182 hsB_v182 hML_v182 hRL_v182
  rw [show 15 + 67 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_v182_0]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_v182_1]
  exact hPK_v182_2

theorem entry182_3201 : proved 3201 3429 sheet182 := by
  change skewCheck 3201 3429 89 0 ⟨38, 52, 15, 15, 6, 1, 58⟩ = true
  exact skewCheck_of_vals hTS_v182 hTR_v182 hPK_z182 hPK_v182 (by decide +kernel)

def sheet210 : Device := ⟨⟨33, 45, 13, 13, 5, 0, 86⟩, 229, 0⟩

private def cML_z210 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_z210 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_z210 : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem hsB_z210 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_z210 : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_z210 := by decide +kernel
private theorem hRL_z210 : buildRInf 0 54 200 1 = rIL_z210 := by decide +kernel
private theorem hPK_z210_0 : pluckerChunk 45 13 13 5 58 0 7 cML_z210 rIL_z210 54 40 31 0 0 = (49146, 437433) := by decide +kernel
private theorem hPK_z210_1 : pluckerChunk 45 13 13 5 58 0 7 cML_z210 rIL_z210 54 31 0 49146 437433 = (54628, 605457) := by decide +kernel
private theorem hPK_z210 : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk hMF_z210 hsB_z210 hML_z210 hRL_z210
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_z210_0]
  exact hPK_z210_1
private def cML_v210 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_v210 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_v210 : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem hsB_v210 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_v210 : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_v210 := by decide +kernel
private theorem hRL_v210 : buildRInf 0 54 200 1 = rIL_v210 := by decide +kernel
private theorem hTS_v210 : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := by decide +kernel
private theorem hTR_v210_0 : triRankChunk 33 13 13 5 46 0 0 = 21180 := by decide +kernel
private theorem hTR_v210 : triRankFastB 33 45 13 13 5 = 21180 := by
  apply triRankFastB_of_chunk
  exact hTR_v210_0
private theorem hPK_v210_0 : pluckerChunk 45 13 13 5 58 0 7 cML_v210 rIL_v210 54 40 31 0 0 = (49146, 437433) := by decide +kernel
private theorem hPK_v210_1 : pluckerChunk 45 13 13 5 58 0 7 cML_v210 rIL_v210 54 31 0 49146 437433 = (54628, 605457) := by decide +kernel
private theorem hPK_v210 : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk hMF_v210 hsB_v210 hML_v210 hRL_v210
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_v210_0]
  exact hPK_v210_1

theorem entry210_2601 : proved 2601 2750 sheet210 := by
  change skewCheck 2601 2750 229 0 ⟨33, 45, 13, 13, 5, 0, 86⟩ = true
  exact skewCheck_of_vals hTS_v210 hTR_v210 hPK_z210 hPK_v210 (by decide +kernel)


end Koala7039.Projection.Cases
