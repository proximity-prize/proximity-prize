import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet22 : Device := ⟨⟨102, 140, 39, 39, 16, 23, 336⟩, 25000000, 16⟩

private def cML_z22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_z22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404]
private theorem hMF_z22 : cFastB 39 39 16 179 39 39 = 408 := by decide +kernel
private theorem hsB_z22 : Nat.sqrt 408 = 20 := by decide +kernel
private theorem hML_z22 : buildCMid 39 39 16 179 (nmin (140 + 1) 39) 0 = cML_z22 := by decide +kernel
private theorem hRL_z22 : buildRInf 16 408 200 1 = rIL_z22 := by decide +kernel
private theorem hPK_z22_0 : pluckerChunk 140 39 39 16 179 16 20 cML_z22 rIL_z22 408 40 178 0 0 = (629676, 12647470) := by decide +kernel
private theorem hPK_z22_1 : pluckerChunk 140 39 39 16 179 16 20 cML_z22 rIL_z22 408 40 138 629676 12647470 = (1930206, 65172109) := by decide +kernel
private theorem hPK_z22_2 : pluckerChunk 140 39 39 16 179 16 20 cML_z22 rIL_z22 408 40 98 1930206 65172109 = (2577966, 116311949) := by decide +kernel
private theorem hPK_z22_3 : pluckerChunk 140 39 39 16 179 16 20 cML_z22 rIL_z22 408 40 58 2577966 116311949 = (2663592, 125824325) := by decide +kernel
private theorem hPK_z22_4 : pluckerChunk 140 39 39 16 179 16 20 cML_z22 rIL_z22 408 40 18 2663592 125824325 = (2663592, 125824325) := by decide +kernel
private theorem hPK_z22_5 : pluckerChunk 140 39 39 16 179 16 20 cML_z22 rIL_z22 408 18 0 2663592 125824325 = (2663592, 125824325) := by decide +kernel
private theorem hPK_z22 : pluckerUGFast 140 39 39 16 179 16 = (2663592, 125824325) := by
  apply pluckerUGFast_of_chunk hMF_z22 hsB_z22 hML_z22 hRL_z22
  rw [show 39 + 179 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_z22_0]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_z22_1]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_z22_2]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_z22_3]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_z22_4]
  exact hPK_z22_5
private def cML_v22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_v22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397]
private theorem hMF_v22 : cFastB 39 39 16 179 39 39 = 408 := by decide +kernel
private theorem hsB_v22 : Nat.sqrt 408 = 20 := by decide +kernel
private theorem hML_v22 : buildCMid 39 39 16 179 (nmin (140 + 1) 39) 0 = cML_v22 := by decide +kernel
private theorem hRL_v22 : buildRInf 23 408 200 1 = rIL_v22 := by decide +kernel
private theorem hTS_v22 : triStatsFast 140 39 39 16 = (49572, 3938696, 1234744) := by decide +kernel
private theorem hTR_v22_0 : triRankChunk 102 39 39 16 80 61 0 = 422620 := by decide +kernel
private theorem hTR_v22_1 : triRankChunk 102 39 39 16 61 0 422620 = 1491308 := by decide +kernel
private theorem hTR_v22 : triRankFastB 102 140 39 39 16 = 1491308 := by
  apply triRankFastB_of_chunk
  rw [show 140 + 1 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_v22_0]
  exact hTR_v22_1
private theorem hPK_v22_0 : pluckerChunk 140 39 39 16 179 23 20 cML_v22 rIL_v22 408 40 178 0 0 = (588264, 15936098) := by decide +kernel
private theorem hPK_v22_1 : pluckerChunk 140 39 39 16 179 23 20 cML_v22 rIL_v22 408 40 138 588264 15936098 = (1772214, 72056033) := by decide +kernel
private theorem hPK_v22_2 : pluckerChunk 140 39 39 16 179 23 20 cML_v22 rIL_v22 408 40 98 1772214 72056033 = (2303339, 117464726) := by decide +kernel
private theorem hPK_v22_3 : pluckerChunk 140 39 39 16 179 23 20 cML_v22 rIL_v22 408 40 58 2303339 117464726 = (2341584, 121936171) := by decide +kernel
private theorem hPK_v22_4 : pluckerChunk 140 39 39 16 179 23 20 cML_v22 rIL_v22 408 40 18 2341584 121936171 = (2341584, 121936171) := by decide +kernel
private theorem hPK_v22_5 : pluckerChunk 140 39 39 16 179 23 20 cML_v22 rIL_v22 408 18 0 2341584 121936171 = (2341584, 121936171) := by decide +kernel
private theorem hPK_v22 : pluckerUGFast 140 39 39 16 179 23 = (2341584, 121936171) := by
  apply pluckerUGFast_of_chunk hMF_v22 hsB_v22 hML_v22 hRL_v22
  rw [show 39 + 179 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_v22_0]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_v22_1]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_v22_2]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_v22_3]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_v22_4]
  exact hPK_v22_5

theorem entry22_2901 : proved 2901 3200 sheet22 := by
  change skewCheck 2901 3200 25000000 16 ⟨102, 140, 39, 39, 16, 23, 336⟩ = true
  exact skewCheck_of_vals hTS_v22 hTR_v22 hPK_z22 hPK_v22 (by decide +kernel)

def sheet50 : Device := ⟨⟨77, 105, 32, 32, 13, 15, 111⟩, 269, 2⟩

private def cML_z50 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_z50 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263]
private theorem hMF_z50 : cFastB 32 32 13 137 32 32 = 280 := by decide +kernel
private theorem hsB_z50 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_z50 : buildCMid 32 32 13 137 (nmin (105 + 1) 32) 0 = cML_z50 := by decide +kernel
private theorem hRL_z50 : buildRInf 2 280 200 1 = rIL_z50 := by decide +kernel
private theorem hPK_z50_0 : pluckerChunk 105 32 32 13 137 2 16 cML_z50 rIL_z50 280 40 129 0 0 = (460283, 3056986) := by decide +kernel
private theorem hPK_z50_1 : pluckerChunk 105 32 32 13 137 2 16 cML_z50 rIL_z50 280 40 89 460283 3056986 = (1143413, 21464864) := by decide +kernel
private theorem hPK_z50_2 : pluckerChunk 105 32 32 13 137 2 16 cML_z50 rIL_z50 280 40 49 1143413 21464864 = (1385053, 36610282) := by decide +kernel
private theorem hPK_z50_3 : pluckerChunk 105 32 32 13 137 2 16 cML_z50 rIL_z50 280 40 9 1385053 36610282 = (1389495, 37020785) := by decide +kernel
private theorem hPK_z50_4 : pluckerChunk 105 32 32 13 137 2 16 cML_z50 rIL_z50 280 9 0 1389495 37020785 = (1389495, 37020785) := by decide +kernel
private theorem hPK_z50 : pluckerUGFast 105 32 32 13 137 2 = (1389495, 37020785) := by
  apply pluckerUGFast_of_chunk hMF_z50 hsB_z50 hML_z50 hRL_z50
  rw [show 32 + 137 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_z50_0]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_z50_1]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_z50_2]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_z50_3]
  exact hPK_z50_4
private def cML_v50 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_v50 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265]
private theorem hMF_v50 : cFastB 32 32 13 137 32 32 = 280 := by decide +kernel
private theorem hsB_v50 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_v50 : buildCMid 32 32 13 137 (nmin (105 + 1) 32) 0 = cML_v50 := by decide +kernel
private theorem hRL_v50 : buildRInf 15 280 200 1 = rIL_v50 := by decide +kernel
private theorem hTS_v50 : triStatsFast 105 32 32 13 = (25200, 1517670, 512190) := by decide +kernel
private theorem hTR_v50_0 : triRankChunk 77 32 32 13 80 26 0 = 402119 := by decide +kernel
private theorem hTR_v50_1 : triRankChunk 77 32 32 13 26 0 402119 = 570035 := by decide +kernel
private theorem hTR_v50 : triRankFastB 77 105 32 32 13 = 570035 := by
  apply triRankFastB_of_chunk
  rw [show 105 + 1 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_v50_0]
  exact hTR_v50_1
private theorem hPK_v50_0 : pluckerChunk 105 32 32 13 137 15 16 cML_v50 rIL_v50 280 40 129 0 0 = (386983, 7840198) := by decide +kernel
private theorem hPK_v50_1 : pluckerChunk 105 32 32 13 137 15 16 cML_v50 rIL_v50 280 40 89 386983 7840198 = (867583, 29135398) := by decide +kernel
private theorem hPK_v50_2 : pluckerChunk 105 32 32 13 137 15 16 cML_v50 rIL_v50 280 40 49 867583 29135398 = (944018, 34977361) := by decide +kernel
private theorem hPK_v50_3 : pluckerChunk 105 32 32 13 137 15 16 cML_v50 rIL_v50 280 40 9 944018 34977361 = (944018, 34977361) := by decide +kernel
private theorem hPK_v50_4 : pluckerChunk 105 32 32 13 137 15 16 cML_v50 rIL_v50 280 9 0 944018 34977361 = (944018, 34977361) := by decide +kernel
private theorem hPK_v50 : pluckerUGFast 105 32 32 13 137 15 = (944018, 34977361) := by
  apply pluckerUGFast_of_chunk hMF_v50 hsB_v50 hML_v50 hRL_v50
  rw [show 32 + 137 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_v50_0]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_v50_1]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_v50_2]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_v50_3]
  exact hPK_v50_4

theorem entry50_2751 : proved 2751 2900 sheet50 := by
  change skewCheck 2751 2900 269 2 ⟨77, 105, 32, 32, 13, 15, 111⟩ = true
  exact skewCheck_of_vals hTS_v50 hTR_v50 hPK_z50 hPK_v50 (by decide +kernel)

def sheet78 : Device := ⟨⟨70, 95, 30, 30, 13, 10, 87⟩, 179, 2⟩

private def cML_z78 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_z78 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247]
private theorem hMF_z78 : cFastB 30 30 13 125 30 30 = 252 := by decide +kernel
private theorem hsB_z78 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_z78 : buildCMid 30 30 13 125 (nmin (95 + 1) 30) 0 = cML_z78 := by decide +kernel
private theorem hRL_z78 : buildRInf 2 252 200 1 = rIL_z78 := by decide +kernel
private theorem hPK_z78_0 : pluckerChunk 95 30 30 13 125 2 15 cML_z78 rIL_z78 252 40 115 0 0 = (389828, 2692351) := by decide +kernel
private theorem hPK_z78_1 : pluckerChunk 95 30 30 13 125 2 15 cML_z78 rIL_z78 252 40 75 389828 2692351 = (894269, 16988753) := by decide +kernel
private theorem hPK_z78_2 : pluckerChunk 95 30 30 13 125 2 15 cML_z78 rIL_z78 252 40 35 894269 16988753 = (1015134, 24448408) := by decide +kernel
private theorem hPK_z78_3 : pluckerChunk 95 30 30 13 125 2 15 cML_z78 rIL_z78 252 35 0 1015134 24448408 = (1015134, 24448408) := by decide +kernel
private theorem hPK_z78 : pluckerUGFast 95 30 30 13 125 2 = (1015134, 24448408) := by
  apply pluckerUGFast_of_chunk hMF_z78 hsB_z78 hML_z78 hRL_z78
  rw [show 30 + 125 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_z78_0]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_z78_1]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_z78_2]
  exact hPK_z78_3
private def cML_v78 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_v78 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235]
private theorem hMF_v78 : cFastB 30 30 13 125 30 30 = 252 := by decide +kernel
private theorem hsB_v78 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_v78 : buildCMid 30 30 13 125 (nmin (95 + 1) 30) 0 = cML_v78 := by decide +kernel
private theorem hRL_v78 : buildRInf 10 252 200 1 = rIL_v78 := by decide +kernel
private theorem hTS_v78 : triStatsFast 95 30 30 13 = (20412, 1117221, 391125) := by decide +kernel
private theorem hTR_v78_0 : triRankChunk 70 30 30 13 80 16 0 = 372540 := by decide +kernel
private theorem hTR_v78_1 : triRankChunk 70 30 30 13 16 0 372540 = 420259 := by decide +kernel
private theorem hTR_v78 : triRankFastB 70 95 30 30 13 = 420259 := by
  apply triRankFastB_of_chunk
  rw [show 95 + 1 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_v78_0]
  exact hTR_v78_1
private theorem hPK_v78_0 : pluckerChunk 95 30 30 13 125 10 15 cML_v78 rIL_v78 252 40 115 0 0 = (344634, 5389171) := by decide +kernel
private theorem hPK_v78_1 : pluckerChunk 95 30 30 13 125 10 15 cML_v78 rIL_v78 252 40 75 344634 5389171 = (723794, 20599691) := by decide +kernel
private theorem hPK_v78_2 : pluckerChunk 95 30 30 13 125 10 15 cML_v78 rIL_v78 252 40 35 723794 20599691 = (765689, 23577465) := by decide +kernel
private theorem hPK_v78_3 : pluckerChunk 95 30 30 13 125 10 15 cML_v78 rIL_v78 252 35 0 765689 23577465 = (765689, 23577465) := by decide +kernel
private theorem hPK_v78 : pluckerUGFast 95 30 30 13 125 10 = (765689, 23577465) := by
  apply pluckerUGFast_of_chunk hMF_v78 hsB_v78 hML_v78 hRL_v78
  rw [show 30 + 125 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_v78_0]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_v78_1]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_v78_2]
  exact hPK_v78_3

theorem entry78_3201 : proved 3201 3429 sheet78 := by
  change skewCheck 3201 3429 179 2 ⟨70, 95, 30, 30, 13, 10, 87⟩ = true
  exact skewCheck_of_vals hTS_v78 hTR_v78 hPK_z78 hPK_v78 (by decide +kernel)

def sheet106 : Device := ⟨⟨60, 82, 25, 25, 11, 9, 79⟩, 279, 1⟩

private def cML_z106 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_z106 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179]
private theorem hMF_z106 : cFastB 25 25 11 107 25 25 = 180 := by decide +kernel
private theorem hsB_z106 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem hML_z106 : buildCMid 25 25 11 107 (nmin (82 + 1) 25) 0 = cML_z106 := by decide +kernel
private theorem hRL_z106 : buildRInf 1 180 200 1 = rIL_z106 := by decide +kernel
private theorem hPK_z106_0 : pluckerChunk 82 25 25 11 107 1 13 cML_z106 rIL_z106 180 40 92 0 0 = (275322, 1861761) := by decide +kernel
private theorem hPK_z106_1 : pluckerChunk 82 25 25 11 107 1 13 cML_z106 rIL_z106 180 40 52 275322 1861761 = (536656, 9821340) := by decide +kernel
private theorem hPK_z106_2 : pluckerChunk 82 25 25 11 107 1 13 cML_z106 rIL_z106 180 40 12 536656 9821340 = (563916, 11472971) := by decide +kernel
private theorem hPK_z106_3 : pluckerChunk 82 25 25 11 107 1 13 cML_z106 rIL_z106 180 12 0 563916 11472971 = (563916, 11472971) := by decide +kernel
private theorem hPK_z106 : pluckerUGFast 82 25 25 11 107 1 = (563916, 11472971) := by
  apply pluckerUGFast_of_chunk hMF_z106 hsB_z106 hML_z106 hRL_z106
  rw [show 25 + 107 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_z106_0]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_z106_1]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_z106_2]
  exact hPK_z106_3
private def cML_v106 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_v106 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171]
private theorem hMF_v106 : cFastB 25 25 11 107 25 25 = 180 := by decide +kernel
private theorem hsB_v106 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem hML_v106 : buildCMid 25 25 11 107 (nmin (82 + 1) 25) 0 = cML_v106 := by decide +kernel
private theorem hRL_v106 : buildRInf 9 180 200 1 = rIL_v106 := by decide +kernel
private theorem hTS_v106 : triStatsFast 82 25 25 11 = (12690, 596850, 202752) := by decide +kernel
private theorem hTR_v106_0 : triRankChunk 60 25 25 11 80 3 0 = 223085 := by decide +kernel
private theorem hTR_v106_1 : triRankChunk 60 25 25 11 3 0 223085 = 223670 := by decide +kernel
private theorem hTR_v106 : triRankFastB 60 82 25 25 11 = 223670 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_v106_0]
  exact hTR_v106_1
private theorem hPK_v106_0 : pluckerChunk 82 25 25 11 107 9 13 cML_v106 rIL_v106 180 40 92 0 0 = (234164, 3787276) := by decide +kernel
private theorem hPK_v106_1 : pluckerChunk 82 25 25 11 107 9 13 cML_v106 rIL_v106 180 40 52 234164 3787276 = (403994, 10854334) := by decide +kernel
private theorem hPK_v106_2 : pluckerChunk 82 25 25 11 107 9 13 cML_v106 rIL_v106 180 40 12 403994 10854334 = (406358, 11023283) := by decide +kernel
private theorem hPK_v106_3 : pluckerChunk 82 25 25 11 107 9 13 cML_v106 rIL_v106 180 12 0 406358 11023283 = (406358, 11023283) := by decide +kernel
private theorem hPK_v106 : pluckerUGFast 82 25 25 11 107 9 = (406358, 11023283) := by
  apply pluckerUGFast_of_chunk hMF_v106 hsB_v106 hML_v106 hRL_v106
  rw [show 25 + 107 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_v106_0]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_v106_1]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_v106_2]
  exact hPK_v106_3

theorem entry106_2901 : proved 2901 3200 sheet106 := by
  change skewCheck 2901 3200 279 1 ⟨60, 82, 25, 25, 11, 9, 79⟩ = true
  exact skewCheck_of_vals hTS_v106 hTR_v106 hPK_z106 hPK_v106 (by decide +kernel)

def sheet134 : Device := ⟨⟨53, 72, 22, 22, 9, 6, 69⟩, 319, 0⟩

private def cML_z134 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_z134 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132]
private theorem hMF_z134 : cFastB 22 22 9 94 22 22 = 140 := by decide +kernel
private theorem hsB_z134 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem hML_z134 : buildCMid 22 22 9 94 (nmin (72 + 1) 22) 0 = cML_z134 := by decide +kernel
private theorem hRL_z134 : buildRInf 0 140 200 1 = rIL_z134 := by decide +kernel
private theorem hPK_z134_0 : pluckerChunk 72 22 22 9 94 0 11 cML_z134 rIL_z134 140 40 76 0 0 = (202862, 1260504) := by decide +kernel
private theorem hPK_z134_1 : pluckerChunk 72 22 22 9 94 0 11 cML_z134 rIL_z134 140 40 36 202862 1260504 = (353061, 5785675) := by decide +kernel
private theorem hPK_z134_2 : pluckerChunk 72 22 22 9 94 0 11 cML_z134 rIL_z134 140 36 0 353061 5785675 = (358325, 6095018) := by decide +kernel
private theorem hPK_z134 : pluckerUGFast 72 22 22 9 94 0 = (358325, 6095018) := by
  apply pluckerUGFast_of_chunk hMF_z134 hsB_z134 hML_z134 hRL_z134
  rw [show 22 + 94 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_z134_0]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_z134_1]
  exact hPK_z134_2
private def cML_v134 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_v134 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133]
private theorem hMF_v134 : cFastB 22 22 9 94 22 22 = 140 := by decide +kernel
private theorem hsB_v134 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem hML_v134 : buildCMid 22 22 9 94 (nmin (72 + 1) 22) 0 = cML_v134 := by decide +kernel
private theorem hRL_v134 : buildRInf 6 140 200 1 = rIL_v134 := by decide +kernel
private theorem hTS_v134 : triStatsFast 72 22 22 9 = (8680, 358505, 120880) := by decide +kernel
private theorem hTR_v134_0 : triRankChunk 53 22 22 9 73 0 0 = 136476 := by decide +kernel
private theorem hTR_v134 : triRankFastB 53 72 22 22 9 = 136476 := by
  apply triRankFastB_of_chunk
  exact hTR_v134_0
private theorem hPK_v134_0 : pluckerChunk 72 22 22 9 94 6 11 cML_v134 rIL_v134 140 40 76 0 0 = (173361, 2423709) := by decide +kernel
private theorem hPK_v134_1 : pluckerChunk 72 22 22 9 94 6 11 cML_v134 rIL_v134 140 40 36 173361 2423709 = (263556, 5917339) := by decide +kernel
private theorem hPK_v134_2 : pluckerChunk 72 22 22 9 94 6 11 cML_v134 rIL_v134 140 36 0 263556 5917339 = (263563, 5917834) := by decide +kernel
private theorem hPK_v134 : pluckerUGFast 72 22 22 9 94 6 = (263563, 5917834) := by
  apply pluckerUGFast_of_chunk hMF_v134 hsB_v134 hML_v134 hRL_v134
  rw [show 22 + 94 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_v134_0]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_v134_1]
  exact hPK_v134_2

theorem entry134_2601 : proved 2601 2750 sheet134 := by
  change skewCheck 2601 2750 319 0 ⟨53, 72, 22, 22, 9, 6, 69⟩ = true
  exact skewCheck_of_vals hTS_v134 hTR_v134 hPK_z134 hPK_v134 (by decide +kernel)

def sheet162 : Device := ⟨⟨42, 58, 16, 16, 5, 0, 249⟩, 319, 0⟩

private def cML_z162 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 62, 66, 69, 71]
private def rIL_z162 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem hMF_z162 : cFastB 16 16 5 74 16 16 = 72 := by decide +kernel
private theorem hsB_z162 : Nat.sqrt 72 = 8 := by decide +kernel
private theorem hML_z162 : buildCMid 16 16 5 74 (nmin (58 + 1) 16) 0 = cML_z162 := by decide +kernel
private theorem hRL_z162 : buildRInf 0 72 200 1 = rIL_z162 := by decide +kernel
private theorem hPK_z162_0 : pluckerChunk 58 16 16 5 74 0 8 cML_z162 rIL_z162 72 40 50 0 0 = (90567, 765535) := by decide +kernel
private theorem hPK_z162_1 : pluckerChunk 58 16 16 5 74 0 8 cML_z162 rIL_z162 72 40 10 90567 765535 = (120027, 1721140) := by decide +kernel
private theorem hPK_z162_2 : pluckerChunk 58 16 16 5 74 0 8 cML_z162 rIL_z162 72 10 0 120027 1721140 = (120027, 1721140) := by decide +kernel
private theorem hPK_z162 : pluckerUGFast 58 16 16 5 74 0 = (120027, 1721140) := by
  apply pluckerUGFast_of_chunk hMF_z162 hsB_z162 hML_z162 hRL_z162
  rw [show 16 + 74 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_z162_0]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_z162_1]
  exact hPK_z162_2
private def cML_v162 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 62, 66, 69, 71]
private def rIL_v162 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem hMF_v162 : cFastB 16 16 5 74 16 16 = 72 := by decide +kernel
private theorem hsB_v162 : Nat.sqrt 72 = 8 := by decide +kernel
private theorem hML_v162 : buildCMid 16 16 5 74 (nmin (58 + 1) 16) 0 = cML_v162 := by decide +kernel
private theorem hRL_v162 : buildRInf 0 72 200 1 = rIL_v162 := by decide +kernel
private theorem hTS_v162 : triStatsFast 58 16 16 5 = (3672, 120642, 35703) := by decide +kernel
private theorem hTR_v162_0 : triRankChunk 42 16 16 5 59 0 0 = 45825 := by decide +kernel
private theorem hTR_v162 : triRankFastB 42 58 16 16 5 = 45825 := by
  apply triRankFastB_of_chunk
  exact hTR_v162_0
private theorem hPK_v162_0 : pluckerChunk 58 16 16 5 74 0 8 cML_v162 rIL_v162 72 40 50 0 0 = (90567, 765535) := by decide +kernel
private theorem hPK_v162_1 : pluckerChunk 58 16 16 5 74 0 8 cML_v162 rIL_v162 72 40 10 90567 765535 = (120027, 1721140) := by decide +kernel
private theorem hPK_v162_2 : pluckerChunk 58 16 16 5 74 0 8 cML_v162 rIL_v162 72 10 0 120027 1721140 = (120027, 1721140) := by decide +kernel
private theorem hPK_v162 : pluckerUGFast 58 16 16 5 74 0 = (120027, 1721140) := by
  apply pluckerUGFast_of_chunk hMF_v162 hsB_v162 hML_v162 hRL_v162
  rw [show 16 + 74 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_v162_0]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_v162_1]
  exact hPK_v162_2

theorem entry162_2031 : proved 2031 2340 sheet162 := by
  change skewCheck 2031 2340 319 0 ⟨42, 58, 16, 16, 5, 0, 249⟩ = true
  exact skewCheck_of_vals hTS_v162 hTR_v162 hPK_z162 hPK_v162 (by decide +kernel)

def sheet190 : Device := ⟨⟨36, 49, 14, 14, 5, 1, 117⟩, 139, 0⟩

private def cML_z190 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_z190 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem hMF_z190 : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem hsB_z190 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem hML_z190 : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_z190 := by decide +kernel
private theorem hRL_z190 : buildRInf 0 60 200 1 = rIL_z190 := by decide +kernel
private theorem hPK_z190_0 : pluckerChunk 49 14 14 5 63 0 7 cML_z190 rIL_z190 60 40 37 0 0 = (61270, 538967) := by decide +kernel
private theorem hPK_z190_1 : pluckerChunk 49 14 14 5 63 0 7 cML_z190 rIL_z190 60 37 0 61270 538967 = (71782, 865907) := by decide +kernel
private theorem hPK_z190 : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk hMF_z190 hsB_z190 hML_z190 hRL_z190
  rw [show 14 + 63 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_z190_0]
  exact hPK_z190_1
private def cML_v190 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_v190 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem hMF_v190 : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem hsB_v190 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem hML_v190 : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_v190 := by decide +kernel
private theorem hRL_v190 : buildRInf 1 60 200 1 = rIL_v190 := by decide +kernel
private theorem hTS_v190 : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := by decide +kernel
private theorem hTR_v190_0 : triRankChunk 36 14 14 5 50 0 0 = 28020 := by decide +kernel
private theorem hTR_v190 : triRankFastB 36 49 14 14 5 = 28020 := by
  apply triRankFastB_of_chunk
  exact hTR_v190_0
private theorem hPK_v190_0 : pluckerChunk 49 14 14 5 63 1 7 cML_v190 rIL_v190 60 40 37 0 0 = (57736, 598529) := by decide +kernel
private theorem hPK_v190_1 : pluckerChunk 49 14 14 5 63 1 7 cML_v190 rIL_v190 60 37 0 57736 598529 = (65757, 861247) := by decide +kernel
private theorem hPK_v190 : pluckerUGFast 49 14 14 5 63 1 = (65757, 861247) := by
  apply pluckerUGFast_of_chunk hMF_v190 hsB_v190 hML_v190 hRL_v190
  rw [show 14 + 63 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_v190_0]
  exact hPK_v190_1

theorem entry190_2751 : proved 2751 2900 sheet190 := by
  change skewCheck 2751 2900 139 0 ⟨36, 49, 14, 14, 5, 1, 117⟩ = true
  exact skewCheck_of_vals hTS_v190 hTR_v190 hPK_z190 hPK_v190 (by decide +kernel)

def sheet218 : Device := ⟨⟨31, 42, 12, 12, 4, 0, 298⟩, 319, 0⟩

private def cML_z218 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_z218 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_z218 : cFastB 12 12 4 54 12 12 = 45 := by decide +kernel
private theorem hsB_z218 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem hML_z218 : buildCMid 12 12 4 54 (nmin (42 + 1) 12) 0 = cML_z218 := by decide +kernel
private theorem hRL_z218 : buildRInf 0 45 200 1 = rIL_z218 := by decide +kernel
private theorem hPK_z218_0 : pluckerChunk 42 12 12 4 54 0 6 cML_z218 rIL_z218 45 40 26 0 0 = (37196, 338886) := by decide +kernel
private theorem hPK_z218_1 : pluckerChunk 42 12 12 4 54 0 6 cML_z218 rIL_z218 45 26 0 37196 338886 = (39660, 414787) := by decide +kernel
private theorem hPK_z218 : pluckerUGFast 42 12 12 4 54 0 = (39660, 414787) := by
  apply pluckerUGFast_of_chunk hMF_z218 hsB_z218 hML_z218 hRL_z218
  rw [show 12 + 54 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_z218_0]
  exact hPK_z218_1
private def cML_v218 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_v218 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_v218 : cFastB 12 12 4 54 12 12 = 45 := by decide +kernel
private theorem hsB_v218 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem hML_v218 : buildCMid 12 12 4 54 (nmin (42 + 1) 12) 0 = cML_v218 := by decide +kernel
private theorem hRL_v218 : buildRInf 0 45 200 1 = rIL_v218 := by decide +kernel
private theorem hTS_v218 : triStatsFast 42 12 12 4 = (1665, 39765, 12190) := by decide +kernel
private theorem hTR_v218_0 : triRankChunk 31 12 12 4 43 0 0 = 15730 := by decide +kernel
private theorem hTR_v218 : triRankFastB 31 42 12 12 4 = 15730 := by
  apply triRankFastB_of_chunk
  exact hTR_v218_0
private theorem hPK_v218_0 : pluckerChunk 42 12 12 4 54 0 6 cML_v218 rIL_v218 45 40 26 0 0 = (37196, 338886) := by decide +kernel
private theorem hPK_v218_1 : pluckerChunk 42 12 12 4 54 0 6 cML_v218 rIL_v218 45 26 0 37196 338886 = (39660, 414787) := by decide +kernel
private theorem hPK_v218 : pluckerUGFast 42 12 12 4 54 0 = (39660, 414787) := by
  apply pluckerUGFast_of_chunk hMF_v218 hsB_v218 hML_v218 hRL_v218
  rw [show 12 + 54 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_v218_0]
  exact hPK_v218_1

theorem entry218_2601 : proved 2601 2750 sheet218 := by
  change skewCheck 2601 2750 319 0 ⟨31, 42, 12, 12, 4, 0, 298⟩ = true
  exact skewCheck_of_vals hTS_v218 hTR_v218 hPK_z218 hPK_v218 (by decide +kernel)


end Koala7039.Projection.Cases
