import ProximityPrize.SubmissionLower.ProjectionRule7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 24000
namespace Koala7039.Projection
open Koala7000.MiddleBanks
def device6 : Device := ⟨⟨102, 140, 39, 39, 16, 23, 336⟩, 25000000, 16⟩

private def cML_z6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_z6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404]
private theorem hMF_z6 : cFastB 39 39 16 179 39 39 = 408 := by decide +kernel
private theorem hsB_z6 : Nat.sqrt 408 = 20 := by decide +kernel
private theorem hML_z6 : buildCMid 39 39 16 179 (nmin (140 + 1) 39) 0 = cML_z6 := by decide +kernel
private theorem hRL_z6 : buildRInf 16 408 200 1 = rIL_z6 := by decide +kernel
private theorem hPK_z6_0 : pluckerChunk 140 39 39 16 179 16 20 cML_z6 rIL_z6 408 40 178 0 0 = (629676, 12647470) := by decide +kernel
private theorem hPK_z6_1 : pluckerChunk 140 39 39 16 179 16 20 cML_z6 rIL_z6 408 40 138 629676 12647470 = (1930206, 65172109) := by decide +kernel
private theorem hPK_z6_2 : pluckerChunk 140 39 39 16 179 16 20 cML_z6 rIL_z6 408 40 98 1930206 65172109 = (2577966, 116311949) := by decide +kernel
private theorem hPK_z6_3 : pluckerChunk 140 39 39 16 179 16 20 cML_z6 rIL_z6 408 40 58 2577966 116311949 = (2663592, 125824325) := by decide +kernel
private theorem hPK_z6_4 : pluckerChunk 140 39 39 16 179 16 20 cML_z6 rIL_z6 408 40 18 2663592 125824325 = (2663592, 125824325) := by decide +kernel
private theorem hPK_z6_5 : pluckerChunk 140 39 39 16 179 16 20 cML_z6 rIL_z6 408 18 0 2663592 125824325 = (2663592, 125824325) := by decide +kernel
private theorem hPK_z6 : pluckerUGFast 140 39 39 16 179 16 = (2663592, 125824325) := by
  apply pluckerUGFast_of_chunk hMF_z6 hsB_z6 hML_z6 hRL_z6
  rw [show 39 + 179 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_0]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_1]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_2]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_3]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_4]
  exact hPK_z6_5
private def cML_v6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_v6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397]
private theorem hMF_v6 : cFastB 39 39 16 179 39 39 = 408 := by decide +kernel
private theorem hsB_v6 : Nat.sqrt 408 = 20 := by decide +kernel
private theorem hML_v6 : buildCMid 39 39 16 179 (nmin (140 + 1) 39) 0 = cML_v6 := by decide +kernel
private theorem hRL_v6 : buildRInf 23 408 200 1 = rIL_v6 := by decide +kernel
private theorem hTS_v6 : triStatsFast 140 39 39 16 = (49572, 3938696, 1234744) := by decide +kernel
private theorem hTR_v6_0 : triRankChunk 102 39 39 16 80 61 0 = 422620 := by decide +kernel
private theorem hTR_v6_1 : triRankChunk 102 39 39 16 61 0 422620 = 1491308 := by decide +kernel
private theorem hTR_v6 : triRankFastB 102 140 39 39 16 = 1491308 := by
  apply triRankFastB_of_chunk
  rw [show 140 + 1 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_0]
  exact hTR_v6_1
private theorem hPK_v6_0 : pluckerChunk 140 39 39 16 179 23 20 cML_v6 rIL_v6 408 40 178 0 0 = (588264, 15936098) := by decide +kernel
private theorem hPK_v6_1 : pluckerChunk 140 39 39 16 179 23 20 cML_v6 rIL_v6 408 40 138 588264 15936098 = (1772214, 72056033) := by decide +kernel
private theorem hPK_v6_2 : pluckerChunk 140 39 39 16 179 23 20 cML_v6 rIL_v6 408 40 98 1772214 72056033 = (2303339, 117464726) := by decide +kernel
private theorem hPK_v6_3 : pluckerChunk 140 39 39 16 179 23 20 cML_v6 rIL_v6 408 40 58 2303339 117464726 = (2341584, 121936171) := by decide +kernel
private theorem hPK_v6_4 : pluckerChunk 140 39 39 16 179 23 20 cML_v6 rIL_v6 408 40 18 2341584 121936171 = (2341584, 121936171) := by decide +kernel
private theorem hPK_v6_5 : pluckerChunk 140 39 39 16 179 23 20 cML_v6 rIL_v6 408 18 0 2341584 121936171 = (2341584, 121936171) := by decide +kernel
private theorem hPK_v6 : pluckerUGFast 140 39 39 16 179 23 = (2341584, 121936171) := by
  apply pluckerUGFast_of_chunk hMF_v6 hsB_v6 hML_v6 hRL_v6
  rw [show 39 + 179 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_0]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_1]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_2]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_3]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_4]
  exact hPK_v6_5

theorem checked6_2901 : proved 2901 3200 device6 := by
  change skewCheck 2901 3200 25000000 16 ⟨102, 140, 39, 39, 16, 23, 336⟩ = true
  exact skewCheck_of_vals hTS_v6 hTR_v6 hPK_z6 hPK_v6 (by decide +kernel)

def device15 : Device := ⟨⟨81, 111, 32, 32, 14, 32, 185⟩, 459, 1⟩

private def cML_z15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_z15 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem hMF_z15 : cFastB 32 32 14 143 32 32 = 285 := by decide +kernel
private theorem hsB_z15 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem hML_z15 : buildCMid 32 32 14 143 (nmin (111 + 1) 32) 0 = cML_z15 := by decide +kernel
private theorem hRL_z15 : buildRInf 1 285 200 1 = rIL_z15 := by decide +kernel
private theorem hPK_z15_0 : pluckerChunk 111 32 32 14 143 1 16 cML_z15 rIL_z15 285 40 135 0 0 = (503161, 2762803) := by decide +kernel
private theorem hPK_z15_1 : pluckerChunk 111 32 32 14 143 1 16 cML_z15 rIL_z15 285 40 95 503161 2762803 = (1294413, 22395186) := by decide +kernel
private theorem hPK_z15_2 : pluckerChunk 111 32 32 14 143 1 16 cML_z15 rIL_z15 285 40 55 1294413 22395186 = (1635128, 43355250) := by decide +kernel
private theorem hPK_z15_3 : pluckerChunk 111 32 32 14 143 1 16 cML_z15 rIL_z15 285 40 15 1635128 43355250 = (1657083, 45359511) := by decide +kernel
private theorem hPK_z15_4 : pluckerChunk 111 32 32 14 143 1 16 cML_z15 rIL_z15 285 15 0 1657083 45359511 = (1657083, 45359511) := by decide +kernel
private theorem hPK_z15 : pluckerUGFast 111 32 32 14 143 1 = (1657083, 45359511) := by
  apply pluckerUGFast_of_chunk hMF_z15 hsB_z15 hML_z15 hRL_z15
  rw [show 32 + 143 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_z15_0]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_z15_1]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_z15_2]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_z15_3]
  exact hPK_z15_4
private def cML_v15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_v15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem hMF_v15 : cFastB 32 32 14 143 32 32 = 285 := by decide +kernel
private theorem hsB_v15 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem hML_v15 : buildCMid 32 32 14 143 (nmin (111 + 1) 32) 0 = cML_v15 := by decide +kernel
private theorem hRL_v15 : buildRInf 32 285 200 1 = rIL_v15 := by decide +kernel
private theorem hTS_v15 : triStatsFast 111 32 32 14 = (27360, 1730425, 561650) := by decide +kernel
private theorem hTR_v15_0 : triRankChunk 81 32 32 14 80 32 0 = 383304 := by decide +kernel
private theorem hTR_v15_1 : triRankChunk 81 32 32 14 32 0 383304 = 652439 := by decide +kernel
private theorem hTR_v15 : triRankFastB 81 111 32 32 14 = 652439 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_v15_0]
  exact hTR_v15_1
private theorem hPK_v15_0 : pluckerChunk 111 32 32 14 143 32 16 cML_v15 rIL_v15 285 40 135 0 0 = (331209, 12325639) := by decide +kernel
private theorem hPK_v15_1 : pluckerChunk 111 32 32 14 143 32 16 cML_v15 rIL_v15 285 40 95 331209 12325639 = (695909, 34305118) := by decide +kernel
private theorem hPK_v15_2 : pluckerChunk 111 32 32 14 143 32 16 cML_v15 rIL_v15 285 40 55 695909 34305118 = (719399, 36438115) := by decide +kernel
private theorem hPK_v15_3 : pluckerChunk 111 32 32 14 143 32 16 cML_v15 rIL_v15 285 40 15 719399 36438115 = (719399, 36438115) := by decide +kernel
private theorem hPK_v15_4 : pluckerChunk 111 32 32 14 143 32 16 cML_v15 rIL_v15 285 15 0 719399 36438115 = (719399, 36438115) := by decide +kernel
private theorem hPK_v15 : pluckerUGFast 111 32 32 14 143 32 = (719399, 36438115) := by
  apply pluckerUGFast_of_chunk hMF_v15 hsB_v15 hML_v15 hRL_v15
  rw [show 32 + 143 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_v15_0]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_v15_1]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_v15_2]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_v15_3]
  exact hPK_v15_4

theorem checked15_3201 : proved 3201 3429 device15 := by
  change skewCheck 3201 3429 459 1 ⟨81, 111, 32, 32, 14, 32, 185⟩ = true
  exact skewCheck_of_vals hTS_v15 hTR_v15 hPK_z15 hPK_v15 (by decide +kernel)

def device24 : Device := ⟨⟨69, 94, 29, 29, 12, 14, 74⟩, 229, 0⟩

private def cML_z24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_z24 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225]
private theorem hMF_z24 : cFastB 29 29 12 123 29 29 = 234 := by decide +kernel
private theorem hsB_z24 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem hML_z24 : buildCMid 29 29 12 123 (nmin (94 + 1) 29) 0 = cML_z24 := by decide +kernel
private theorem hRL_z24 : buildRInf 0 234 200 1 = rIL_z24 := by decide +kernel
private theorem hPK_z24_0 : pluckerChunk 94 29 29 12 123 0 15 cML_z24 rIL_z24 234 40 112 0 0 = (382560, 1828919) := by decide +kernel
private theorem hPK_z24_1 : pluckerChunk 94 29 29 12 123 0 15 cML_z24 rIL_z24 234 40 72 382560 1828919 = (879893, 14235617) := by decide +kernel
private theorem hPK_z24_2 : pluckerChunk 94 29 29 12 123 0 15 cML_z24 rIL_z24 234 40 32 879893 14235617 = (1016464, 22274635) := by decide +kernel
private theorem hPK_z24_3 : pluckerChunk 94 29 29 12 123 0 15 cML_z24 rIL_z24 234 32 0 1016464 22274635 = (1016577, 22284796) := by decide +kernel
private theorem hPK_z24 : pluckerUGFast 94 29 29 12 123 0 = (1016577, 22284796) := by
  apply pluckerUGFast_of_chunk hMF_z24 hsB_z24 hML_z24 hRL_z24
  rw [show 29 + 123 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_z24_0]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_z24_1]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_z24_2]
  exact hPK_z24_3
private def cML_v24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_v24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214]
private theorem hMF_v24 : cFastB 29 29 12 123 29 29 = 234 := by decide +kernel
private theorem hsB_v24 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem hML_v24 : buildCMid 29 29 12 123 (nmin (94 + 1) 29) 0 = cML_v24 := by decide +kernel
private theorem hRL_v24 : buildRInf 14 234 200 1 = rIL_v24 := by decide +kernel
private theorem hTS_v24 : triStatsFast 94 29 29 12 = (18837, 1017120, 347282) := by decide +kernel
private theorem hTR_v24_0 : triRankChunk 69 29 29 12 80 15 0 = 342449 := by decide +kernel
private theorem hTR_v24_1 : triRankChunk 69 29 29 12 15 0 342449 = 382008 := by decide +kernel
private theorem hTR_v24 : triRankFastB 69 94 29 29 12 = 382008 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_v24_0]
  exact hTR_v24_1
private theorem hPK_v24_0 : pluckerChunk 94 29 29 12 123 14 15 cML_v24 rIL_v24 234 40 112 0 0 = (306280, 6146357) := by decide +kernel
private theorem hPK_v24_1 : pluckerChunk 94 29 29 12 123 14 15 cML_v24 rIL_v24 234 40 72 306280 6146357 = (603800, 19500411) := by decide +kernel
private theorem hPK_v24_2 : pluckerChunk 94 29 29 12 123 14 15 cML_v24 rIL_v24 234 40 32 603800 19500411 = (622092, 20874023) := by decide +kernel
private theorem hPK_v24_3 : pluckerChunk 94 29 29 12 123 14 15 cML_v24 rIL_v24 234 32 0 622092 20874023 = (622092, 20874023) := by decide +kernel
private theorem hPK_v24 : pluckerUGFast 94 29 29 12 123 14 = (622092, 20874023) := by
  apply pluckerUGFast_of_chunk hMF_v24 hsB_v24 hML_v24 hRL_v24
  rw [show 29 + 123 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_v24_0]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_v24_1]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_v24_2]
  exact hPK_v24_3

theorem checked24_3201 : proved 3201 3429 device24 := by
  change skewCheck 3201 3429 229 0 ⟨69, 94, 29, 29, 12, 14, 74⟩ = true
  exact skewCheck_of_vals hTS_v24 hTR_v24 hPK_z24 hPK_v24 (by decide +kernel)

def device33 : Device := ⟨⟨51, 70, 21, 21, 8, 1, 205⟩, 199, 1⟩

private def cML_z33 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_z33 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118]
private theorem hMF_z33 : cFastB 21 21 8 91 21 21 = 126 := by decide +kernel
private theorem hsB_z33 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem hML_z33 : buildCMid 21 21 8 91 (nmin (70 + 1) 21) 0 = cML_z33 := by decide +kernel
private theorem hRL_z33 : buildRInf 1 126 200 1 = rIL_z33 := by decide +kernel
private theorem hPK_z33_0 : pluckerChunk 70 21 21 8 91 1 11 cML_z33 rIL_z33 126 40 72 0 0 = (175882, 1421736) := by decide +kernel
private theorem hPK_z33_1 : pluckerChunk 70 21 21 8 91 1 11 cML_z33 rIL_z33 126 40 32 175882 1421736 = (284667, 5000359) := by decide +kernel
private theorem hPK_z33_2 : pluckerChunk 70 21 21 8 91 1 11 cML_z33 rIL_z33 126 32 0 284667 5000359 = (285799, 5070101) := by decide +kernel
private theorem hPK_z33 : pluckerUGFast 70 21 21 8 91 1 = (285799, 5070101) := by
  apply pluckerUGFast_of_chunk hMF_z33 hsB_z33 hML_z33 hRL_z33
  rw [show 21 + 91 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_z33_0]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_z33_1]
  exact hPK_z33_2
private def cML_v33 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_v33 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118]
private theorem hMF_v33 : cFastB 21 21 8 91 21 21 = 126 := by decide +kernel
private theorem hsB_v33 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem hML_v33 : buildCMid 21 21 8 91 (nmin (70 + 1) 21) 0 = cML_v33 := by decide +kernel
private theorem hRL_v33 : buildRInf 1 126 200 1 = rIL_v33 := by decide +kernel
private theorem hTS_v33 : triStatsFast 70 21 21 8 = (7623, 305382, 100386) := by decide +kernel
private theorem hTR_v33_0 : triRankChunk 51 21 21 8 71 0 0 = 114245 := by decide +kernel
private theorem hTR_v33 : triRankFastB 51 70 21 21 8 = 114245 := by
  apply triRankFastB_of_chunk
  exact hTR_v33_0
private theorem hPK_v33_0 : pluckerChunk 70 21 21 8 91 1 11 cML_v33 rIL_v33 126 40 72 0 0 = (175882, 1421736) := by decide +kernel
private theorem hPK_v33_1 : pluckerChunk 70 21 21 8 91 1 11 cML_v33 rIL_v33 126 40 32 175882 1421736 = (284667, 5000359) := by decide +kernel
private theorem hPK_v33_2 : pluckerChunk 70 21 21 8 91 1 11 cML_v33 rIL_v33 126 32 0 284667 5000359 = (285799, 5070101) := by decide +kernel
private theorem hPK_v33 : pluckerUGFast 70 21 21 8 91 1 = (285799, 5070101) := by
  apply pluckerUGFast_of_chunk hMF_v33 hsB_v33 hML_v33 hRL_v33
  rw [show 21 + 91 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_v33_0]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_v33_1]
  exact hPK_v33_2

theorem checked33_1761 : proved 1761 2030 device33 := by
  change skewCheck 1761 2030 199 1 ⟨51, 70, 21, 21, 8, 1, 205⟩ = true
  exact skewCheck_of_vals hTS_v33 hTR_v33 hPK_z33 hPK_v33 (by decide +kernel)

def device42 : Device := ⟨⟨43, 59, 17, 17, 7, 0, 239⟩, 229, 0⟩

private def cML_z42 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_z42 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem hMF_z42 : cFastB 17 17 7 76 17 17 = 88 := by decide +kernel
private theorem hsB_z42 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_z42 : buildCMid 17 17 7 76 (nmin (59 + 1) 17) 0 = cML_z42 := by decide +kernel
private theorem hRL_z42 : buildRInf 0 88 200 1 = rIL_z42 := by decide +kernel
private theorem hPK_z42_0 : pluckerChunk 59 17 17 7 76 0 9 cML_z42 rIL_z42 88 40 53 0 0 = (110366, 861680) := by decide +kernel
private theorem hPK_z42_1 : pluckerChunk 59 17 17 7 76 0 9 cML_z42 rIL_z42 88 40 13 110366 861680 = (152234, 2177049) := by decide +kernel
private theorem hPK_z42_2 : pluckerChunk 59 17 17 7 76 0 9 cML_z42 rIL_z42 88 13 0 152234 2177049 = (152234, 2177049) := by decide +kernel
private theorem hPK_z42 : pluckerUGFast 59 17 17 7 76 0 = (152234, 2177049) := by
  apply pluckerUGFast_of_chunk hMF_z42 hsB_z42 hML_z42 hRL_z42
  rw [show 17 + 76 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_z42_0]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_z42_1]
  exact hPK_z42_2
private def cML_v42 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_v42 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem hMF_v42 : cFastB 17 17 7 76 17 17 = 88 := by decide +kernel
private theorem hsB_v42 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_v42 : buildCMid 17 17 7 76 (nmin (59 + 1) 17) 0 = cML_v42 := by decide +kernel
private theorem hRL_v42 : buildRInf 0 88 200 1 = rIL_v42 := by decide +kernel
private theorem hTS_v42 : triStatsFast 59 17 17 7 = (4532, 152284, 48716) := by decide +kernel
private theorem hTR_v42_0 : triRankChunk 43 17 17 7 60 0 0 = 57832 := by decide +kernel
private theorem hTR_v42 : triRankFastB 43 59 17 17 7 = 57832 := by
  apply triRankFastB_of_chunk
  exact hTR_v42_0
private theorem hPK_v42_0 : pluckerChunk 59 17 17 7 76 0 9 cML_v42 rIL_v42 88 40 53 0 0 = (110366, 861680) := by decide +kernel
private theorem hPK_v42_1 : pluckerChunk 59 17 17 7 76 0 9 cML_v42 rIL_v42 88 40 13 110366 861680 = (152234, 2177049) := by decide +kernel
private theorem hPK_v42_2 : pluckerChunk 59 17 17 7 76 0 9 cML_v42 rIL_v42 88 13 0 152234 2177049 = (152234, 2177049) := by decide +kernel
private theorem hPK_v42 : pluckerUGFast 59 17 17 7 76 0 = (152234, 2177049) := by
  apply pluckerUGFast_of_chunk hMF_v42 hsB_v42 hML_v42 hRL_v42
  rw [show 17 + 76 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_v42_0]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_v42_1]
  exact hPK_v42_2

theorem checked42_1761 : proved 1761 2030 device42 := by
  change skewCheck 1761 2030 229 0 ⟨43, 59, 17, 17, 7, 0, 239⟩ = true
  exact skewCheck_of_vals hTS_v42 hTR_v42 hPK_z42 hPK_v42 (by decide +kernel)

def device51 : Device := ⟨⟨33, 45, 13, 13, 6, 1, 76⟩, 99, 0⟩

private def cML_z51 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 41, 46, 50, 53, 55]
private def rIL_z51 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_z51 : cFastB 13 13 6 58 13 13 = 56 := by decide +kernel
private theorem hsB_z51 : Nat.sqrt 56 = 7 := by decide +kernel
private theorem hML_z51 : buildCMid 13 13 6 58 (nmin (45 + 1) 13) 0 = cML_z51 := by decide +kernel
private theorem hRL_z51 : buildRInf 0 56 200 1 = rIL_z51 := by decide +kernel
private theorem hPK_z51_0 : pluckerChunk 45 13 13 6 58 0 7 cML_z51 rIL_z51 56 40 31 0 0 = (50876, 449357) := by decide +kernel
private theorem hPK_z51_1 : pluckerChunk 45 13 13 6 58 0 7 cML_z51 rIL_z51 56 31 0 50876 449357 = (56700, 627022) := by decide +kernel
private theorem hPK_z51 : pluckerUGFast 45 13 13 6 58 0 = (56700, 627022) := by
  apply pluckerUGFast_of_chunk hMF_z51 hsB_z51 hML_z51 hRL_z51
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_z51_0]
  exact hPK_z51_1
private def cML_v51 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 41, 46, 50, 53, 55]
private def rIL_v51 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem hMF_v51 : cFastB 13 13 6 58 13 13 = 56 := by decide +kernel
private theorem hsB_v51 : Nat.sqrt 56 = 7 := by decide +kernel
private theorem hML_v51 : buildCMid 13 13 6 58 (nmin (45 + 1) 13) 0 = cML_v51 := by decide +kernel
private theorem hRL_v51 : buildRInf 1 56 200 1 = rIL_v51 := by decide +kernel
private theorem hTS_v51 : triStatsFast 45 13 13 6 = (2212, 56700, 18284) := by decide +kernel
private theorem hTR_v51_0 : triRankChunk 33 13 13 6 46 0 0 = 21952 := by decide +kernel
private theorem hTR_v51 : triRankFastB 33 45 13 13 6 = 21952 := by
  apply triRankFastB_of_chunk
  exact hTR_v51_0
private theorem hPK_v51_0 : pluckerChunk 45 13 13 6 58 1 7 cML_v51 rIL_v51 56 40 31 0 0 = (47510, 491651) := by decide +kernel
private theorem hPK_v51_1 : pluckerChunk 45 13 13 6 58 1 7 cML_v51 rIL_v51 56 31 0 47510 491651 = (51623, 623879) := by decide +kernel
private theorem hPK_v51 : pluckerUGFast 45 13 13 6 58 1 = (51623, 623879) := by
  apply pluckerUGFast_of_chunk hMF_v51 hsB_v51 hML_v51 hRL_v51
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_v51_0]
  exact hPK_v51_1

theorem checked51_3201 : proved 3201 3429 device51 := by
  change skewCheck 3201 3429 99 0 ⟨33, 45, 13, 13, 6, 1, 76⟩ = true
  exact skewCheck_of_vals hTS_v51 hTR_v51 hPK_z51 hPK_v51 (by decide +kernel)


end Koala7039.Projection
