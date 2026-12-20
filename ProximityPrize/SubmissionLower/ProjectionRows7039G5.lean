import ProximityPrize.SubmissionLower.ProjectionRule7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 24000
namespace Koala7039.Projection
open Koala7000.MiddleBanks
def device5 : Device := ⟨⟨108, 148, 42, 42, 18, 24, 353⟩, 25000000, 18⟩

private def cML_z5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 322, 339, 355, 370, 384, 397, 409, 420, 430, 439, 447, 454, 460, 465, 469, 472, 474]
private def rIL_z5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448]
private theorem hMF_z5 : cFastB 42 42 18 190 42 42 = 475 := by decide +kernel
private theorem hsB_z5 : Nat.sqrt 475 = 21 := by decide +kernel
private theorem hML_z5 : buildCMid 42 42 18 190 (nmin (148 + 1) 42) 0 = cML_z5 := by decide +kernel
private theorem hRL_z5 : buildRInf 18 475 200 1 = rIL_z5 := by decide +kernel
private theorem hPK_z5_0 : pluckerChunk 148 42 42 18 190 18 21 cML_z5 rIL_z5 475 40 192 0 0 = (668799, 14738055) := by decide +kernel
private theorem hPK_z5_1 : pluckerChunk 148 42 42 18 190 18 21 cML_z5 rIL_z5 475 40 152 668799 14738055 = (2313196, 80472305) := by decide +kernel
private theorem hPK_z5_2 : pluckerChunk 148 42 42 18 190 18 21 cML_z5 rIL_z5 475 40 112 2313196 80472305 = (3204056, 150626405) := by decide +kernel
private theorem hPK_z5_3 : pluckerChunk 148 42 42 18 190 18 21 cML_z5 rIL_z5 475 40 72 3204056 150626405 = (3384465, 170911580) := by decide +kernel
private theorem hPK_z5_4 : pluckerChunk 148 42 42 18 190 18 21 cML_z5 rIL_z5 475 40 32 3384465 170911580 = (3384465, 170911580) := by decide +kernel
private theorem hPK_z5_5 : pluckerChunk 148 42 42 18 190 18 21 cML_z5 rIL_z5 475 32 0 3384465 170911580 = (3384465, 170911580) := by decide +kernel
private theorem hPK_z5 : pluckerUGFast 148 42 42 18 190 18 = (3384465, 170911580) := by
  apply pluckerUGFast_of_chunk hMF_z5 hsB_z5 hML_z5 hRL_z5
  rw [show 42 + 190 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_0]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_1]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_2]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_3]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_4]
  exact hPK_z5_5
private def cML_v5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 322, 339, 355, 370, 384, 397, 409, 420, 430, 439, 447, 454, 460, 465, 469, 472, 474]
private def rIL_v5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469]
private theorem hMF_v5 : cFastB 42 42 18 190 42 42 = 475 := by decide +kernel
private theorem hsB_v5 : Nat.sqrt 475 = 21 := by decide +kernel
private theorem hML_v5 : buildCMid 42 42 18 190 (nmin (148 + 1) 42) 0 = cML_v5 := by decide +kernel
private theorem hRL_v5 : buildRInf 24 475 200 1 = rIL_v5 := by decide +kernel
private theorem hTS_v5 : triStatsFast 148 42 42 18 = (60800, 5118125, 1639130) := by decide +kernel
private theorem hTR_v5_0 : triRankChunk 108 42 42 18 80 69 0 = 466065 := by decide +kernel
private theorem hTR_v5_1 : triRankChunk 108 42 42 18 69 0 466065 = 1933344 := by decide +kernel
private theorem hTR_v5 : triRankFastB 108 148 42 42 18 = 1933344 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_0]
  exact hTR_v5_1
private theorem hPK_v5_0 : pluckerChunk 148 42 42 18 190 24 21 cML_v5 rIL_v5 475 40 192 0 0 = (633117, 17752545) := by decide +kernel
private theorem hPK_v5_1 : pluckerChunk 148 42 42 18 190 24 21 cML_v5 rIL_v5 475 40 152 633117 17752545 = (2161833, 88060081) := by decide +kernel
private theorem hPK_v5_2 : pluckerChunk 148 42 42 18 190 24 21 cML_v5 rIL_v5 475 40 112 2161833 88060081 = (2936453, 153540581) := by decide +kernel
private theorem hPK_v5_3 : pluckerChunk 148 42 42 18 190 24 21 cML_v5 rIL_v5 475 40 72 2936453 153540581 = (3047229, 166513004) := by decide +kernel
private theorem hPK_v5_4 : pluckerChunk 148 42 42 18 190 24 21 cML_v5 rIL_v5 475 40 32 3047229 166513004 = (3047229, 166513004) := by decide +kernel
private theorem hPK_v5_5 : pluckerChunk 148 42 42 18 190 24 21 cML_v5 rIL_v5 475 32 0 3047229 166513004 = (3047229, 166513004) := by decide +kernel
private theorem hPK_v5 : pluckerUGFast 148 42 42 18 190 24 = (3047229, 166513004) := by
  apply pluckerUGFast_of_chunk hMF_v5 hsB_v5 hML_v5 hRL_v5
  rw [show 42 + 190 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_0]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_1]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_2]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_3]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_4]
  exact hPK_v5_5

theorem checked5_2601 : proved 2601 2900 device5 := by
  change skewCheck 2601 2900 25000000 18 ⟨108, 148, 42, 42, 18, 24, 353⟩ = true
  exact skewCheck_of_vals hTS_v5 hTR_v5 hPK_z5 hPK_v5 (by decide +kernel)

def device14 : Device := ⟨⟨81, 111, 32, 32, 14, 32, 227⟩, 459, 1⟩

private def cML_z14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_z14 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem hMF_z14 : cFastB 32 32 14 143 32 32 = 285 := by decide +kernel
private theorem hsB_z14 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem hML_z14 : buildCMid 32 32 14 143 (nmin (111 + 1) 32) 0 = cML_z14 := by decide +kernel
private theorem hRL_z14 : buildRInf 1 285 200 1 = rIL_z14 := by decide +kernel
private theorem hPK_z14_0 : pluckerChunk 111 32 32 14 143 1 16 cML_z14 rIL_z14 285 40 135 0 0 = (503161, 2762803) := by decide +kernel
private theorem hPK_z14_1 : pluckerChunk 111 32 32 14 143 1 16 cML_z14 rIL_z14 285 40 95 503161 2762803 = (1294413, 22395186) := by decide +kernel
private theorem hPK_z14_2 : pluckerChunk 111 32 32 14 143 1 16 cML_z14 rIL_z14 285 40 55 1294413 22395186 = (1635128, 43355250) := by decide +kernel
private theorem hPK_z14_3 : pluckerChunk 111 32 32 14 143 1 16 cML_z14 rIL_z14 285 40 15 1635128 43355250 = (1657083, 45359511) := by decide +kernel
private theorem hPK_z14_4 : pluckerChunk 111 32 32 14 143 1 16 cML_z14 rIL_z14 285 15 0 1657083 45359511 = (1657083, 45359511) := by decide +kernel
private theorem hPK_z14 : pluckerUGFast 111 32 32 14 143 1 = (1657083, 45359511) := by
  apply pluckerUGFast_of_chunk hMF_z14 hsB_z14 hML_z14 hRL_z14
  rw [show 32 + 143 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_z14_0]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_z14_1]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_z14_2]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_z14_3]
  exact hPK_z14_4
private def cML_v14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_v14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem hMF_v14 : cFastB 32 32 14 143 32 32 = 285 := by decide +kernel
private theorem hsB_v14 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem hML_v14 : buildCMid 32 32 14 143 (nmin (111 + 1) 32) 0 = cML_v14 := by decide +kernel
private theorem hRL_v14 : buildRInf 32 285 200 1 = rIL_v14 := by decide +kernel
private theorem hTS_v14 : triStatsFast 111 32 32 14 = (27360, 1730425, 561650) := by decide +kernel
private theorem hTR_v14_0 : triRankChunk 81 32 32 14 80 32 0 = 383304 := by decide +kernel
private theorem hTR_v14_1 : triRankChunk 81 32 32 14 32 0 383304 = 652439 := by decide +kernel
private theorem hTR_v14 : triRankFastB 81 111 32 32 14 = 652439 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_v14_0]
  exact hTR_v14_1
private theorem hPK_v14_0 : pluckerChunk 111 32 32 14 143 32 16 cML_v14 rIL_v14 285 40 135 0 0 = (331209, 12325639) := by decide +kernel
private theorem hPK_v14_1 : pluckerChunk 111 32 32 14 143 32 16 cML_v14 rIL_v14 285 40 95 331209 12325639 = (695909, 34305118) := by decide +kernel
private theorem hPK_v14_2 : pluckerChunk 111 32 32 14 143 32 16 cML_v14 rIL_v14 285 40 55 695909 34305118 = (719399, 36438115) := by decide +kernel
private theorem hPK_v14_3 : pluckerChunk 111 32 32 14 143 32 16 cML_v14 rIL_v14 285 40 15 719399 36438115 = (719399, 36438115) := by decide +kernel
private theorem hPK_v14_4 : pluckerChunk 111 32 32 14 143 32 16 cML_v14 rIL_v14 285 15 0 719399 36438115 = (719399, 36438115) := by decide +kernel
private theorem hPK_v14 : pluckerUGFast 111 32 32 14 143 32 = (719399, 36438115) := by
  apply pluckerUGFast_of_chunk hMF_v14 hsB_v14 hML_v14 hRL_v14
  rw [show 32 + 143 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_v14_0]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_v14_1]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_v14_2]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_v14_3]
  exact hPK_v14_4

theorem checked14_2901 : proved 2901 3200 device14 := by
  change skewCheck 2901 3200 459 1 ⟨81, 111, 32, 32, 14, 32, 227⟩ = true
  exact skewCheck_of_vals hTS_v14 hTR_v14 hPK_z14 hPK_v14 (by decide +kernel)

def device23 : Device := ⟨⟨70, 96, 29, 29, 11, 2, 181⟩, 8500000, 11⟩

private def cML_z23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 173, 183, 192, 200, 207, 213, 218, 222, 225, 227]
private def rIL_z23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222]
private theorem hMF_z23 : cFastB 29 29 11 125 29 29 = 228 := by decide +kernel
private theorem hsB_z23 : Nat.sqrt 228 = 15 := by decide +kernel
private theorem hML_z23 : buildCMid 29 29 11 125 (nmin (96 + 1) 29) 0 = cML_z23 := by decide +kernel
private theorem hRL_z23 : buildRInf 11 228 200 1 = rIL_z23 := by decide +kernel
private theorem hPK_z23_0 : pluckerChunk 96 29 29 11 125 11 15 cML_z23 rIL_z23 228 40 114 0 0 = (325600, 5564686) := by decide +kernel
private theorem hPK_z23_1 : pluckerChunk 96 29 29 11 125 11 15 cML_z23 rIL_z23 228 40 74 325600 5564686 = (661200, 19791966) := by decide +kernel
private theorem hPK_z23_2 : pluckerChunk 96 29 29 11 125 11 15 cML_z23 rIL_z23 228 40 34 661200 19791966 = (695475, 22300828) := by decide +kernel
private theorem hPK_z23_3 : pluckerChunk 96 29 29 11 125 11 15 cML_z23 rIL_z23 228 34 0 695475 22300828 = (695475, 22300828) := by decide +kernel
private theorem hPK_z23 : pluckerUGFast 96 29 29 11 125 11 = (695475, 22300828) := by
  apply pluckerUGFast_of_chunk hMF_z23 hsB_z23 hML_z23 hRL_z23
  rw [show 29 + 125 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_z23_0]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_z23_1]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_z23_2]
  exact hPK_z23_3
private def cML_v23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 173, 183, 192, 200, 207, 213, 218, 222, 225, 227]
private def rIL_v23 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216]
private theorem hMF_v23 : cFastB 29 29 11 125 29 29 = 228 := by decide +kernel
private theorem hsB_v23 : Nat.sqrt 228 = 15 := by decide +kernel
private theorem hML_v23 : buildCMid 29 29 11 125 (nmin (96 + 1) 29) 0 = cML_v23 := by decide +kernel
private theorem hRL_v23 : buildRInf 2 228 200 1 = rIL_v23 := by decide +kernel
private theorem hTS_v23 : triStatsFast 96 29 29 11 = (18810, 1034474, 343048) := by decide +kernel
private theorem hTR_v23_0 : triRankChunk 70 29 29 11 80 17 0 = 330805 := by decide +kernel
private theorem hTR_v23_1 : triRankChunk 70 29 29 11 17 0 330805 = 385082 := by decide +kernel
private theorem hTR_v23 : triRankFastB 70 96 29 29 11 = 385082 := by
  apply triRankFastB_of_chunk
  rw [show 96 + 1 = 80 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_v23_0]
  exact hTR_v23_1
private theorem hPK_v23_0 : pluckerChunk 96 29 29 11 125 2 15 cML_v23 rIL_v23 228 40 114 0 0 = (373967, 2706667) := by decide +kernel
private theorem hPK_v23_1 : pluckerChunk 96 29 29 11 125 2 15 cML_v23 rIL_v23 228 40 74 373967 2706667 = (830966, 16314964) := by decide +kernel
private theorem hPK_v23_2 : pluckerChunk 96 29 29 11 125 2 15 cML_v23 rIL_v23 228 40 34 830966 16314964 = (939797, 23196565) := by decide +kernel
private theorem hPK_v23_3 : pluckerChunk 96 29 29 11 125 2 15 cML_v23 rIL_v23 228 34 0 939797 23196565 = (939797, 23196565) := by decide +kernel
private theorem hPK_v23 : pluckerUGFast 96 29 29 11 125 2 = (939797, 23196565) := by
  apply pluckerUGFast_of_chunk hMF_v23 hsB_v23 hML_v23 hRL_v23
  rw [show 29 + 125 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_v23_0]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_v23_1]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_v23_2]
  exact hPK_v23_3

theorem checked23_1761 : proved 1761 2030 device23 := by
  change skewCheck 1761 2030 8500000 11 ⟨70, 96, 29, 29, 11, 2, 181⟩ = true
  exact skewCheck_of_vals hTS_v23 hTR_v23 hPK_z23 hPK_v23 (by decide +kernel)

def device32 : Device := ⟨⟨52, 71, 22, 22, 9, 2, 102⟩, 199, 1⟩

private def cML_z32 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_z32 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem hMF_z32 : cFastB 22 22 9 93 22 22 = 140 := by decide +kernel
private theorem hsB_z32 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem hML_z32 : buildCMid 22 22 9 93 (nmin (71 + 1) 22) 0 = cML_z32 := by decide +kernel
private theorem hRL_z32 : buildRInf 1 140 200 1 = rIL_z32 := by decide +kernel
private theorem hPK_z32_0 : pluckerChunk 71 22 22 9 93 1 11 cML_z32 rIL_z32 140 40 75 0 0 = (193628, 1485390) := by decide +kernel
private theorem hPK_z32_1 : pluckerChunk 71 22 22 9 93 1 11 cML_z32 rIL_z32 140 40 35 193628 1485390 = (324243, 5666578) := by decide +kernel
private theorem hPK_z32_2 : pluckerChunk 71 22 22 9 93 1 11 cML_z32 rIL_z32 140 35 0 324243 5666578 = (326533, 5805474) := by decide +kernel
private theorem hPK_z32 : pluckerUGFast 71 22 22 9 93 1 = (326533, 5805474) := by
  apply pluckerUGFast_of_chunk hMF_z32 hsB_z32 hML_z32 hRL_z32
  rw [show 22 + 93 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_z32_0]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_z32_1]
  exact hPK_z32_2
private def cML_v32 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_v32 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135]
private theorem hMF_v32 : cFastB 22 22 9 93 22 22 = 140 := by decide +kernel
private theorem hsB_v32 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem hML_v32 : buildCMid 22 22 9 93 (nmin (71 + 1) 22) 0 = cML_v32 := by decide +kernel
private theorem hRL_v32 : buildRInf 2 140 200 1 = rIL_v32 := by decide +kernel
private theorem hTS_v32 : triStatsFast 71 22 22 9 = (8540, 348425, 118875) := by decide +kernel
private theorem hTR_v32_0 : triRankChunk 52 22 22 9 72 0 0 = 130596 := by decide +kernel
private theorem hTR_v32 : triRankFastB 52 71 22 22 9 = 130596 := by
  apply triRankFastB_of_chunk
  exact hTR_v32_0
private theorem hPK_v32_0 : pluckerChunk 71 22 22 9 93 2 11 cML_v32 rIL_v32 140 40 75 0 0 = (188277, 1707154) := by decide +kernel
private theorem hPK_v32_1 : pluckerChunk 71 22 22 9 93 2 11 cML_v32 rIL_v32 140 40 35 188277 1707154 = (307022, 5712247) := by decide +kernel
private theorem hPK_v32_2 : pluckerChunk 71 22 22 9 93 2 11 cML_v32 rIL_v32 140 35 0 307022 5712247 = (308130, 5781669) := by decide +kernel
private theorem hPK_v32 : pluckerUGFast 71 22 22 9 93 2 = (308130, 5781669) := by
  apply pluckerUGFast_of_chunk hMF_v32 hsB_v32 hML_v32 hRL_v32
  rw [show 22 + 93 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_v32_0]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_v32_1]
  exact hPK_v32_2

theorem checked32_2031 : proved 2031 2340 device32 := by
  change skewCheck 2031 2340 199 1 ⟨52, 71, 22, 22, 9, 2, 102⟩ = true
  exact skewCheck_of_vals hTS_v32 hTR_v32 hPK_z32 hPK_v32 (by decide +kernel)

def device41 : Device := ⟨⟨44, 60, 18, 18, 7, 1, 112⟩, 229, 0⟩

private def cML_z41 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_z41 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem hMF_z41 : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem hsB_z41 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem hML_z41 : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_z41 := by decide +kernel
private theorem hRL_z41 : buildRInf 0 96 200 1 = rIL_z41 := by decide +kernel
private theorem hPK_z41_0 : pluckerChunk 60 18 18 7 78 0 9 cML_z41 rIL_z41 96 40 56 0 0 = (120799, 904018) := by decide +kernel
private theorem hPK_z41_1 : pluckerChunk 60 18 18 7 78 0 9 cML_z41 rIL_z41 96 40 16 120799 904018 = (171250, 2463168) := by decide +kernel
private theorem hPK_z41_2 : pluckerChunk 60 18 18 7 78 0 9 cML_z41 rIL_z41 96 16 0 171250 2463168 = (171250, 2463168) := by decide +kernel
private theorem hPK_z41 : pluckerUGFast 60 18 18 7 78 0 = (171250, 2463168) := by
  apply pluckerUGFast_of_chunk hMF_z41 hsB_z41 hML_z41 hRL_z41
  rw [show 18 + 78 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_z41_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_z41_1]
  exact hPK_z41_2
private def cML_v41 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_v41 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem hMF_v41 : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem hsB_v41 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem hML_v41 : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_v41 := by decide +kernel
private theorem hRL_v41 : buildRInf 1 96 200 1 = rIL_v41 := by decide +kernel
private theorem hTS_v41 : triStatsFast 60 18 18 7 = (4992, 171400, 56384) := by decide +kernel
private theorem hTR_v41_0 : triRankChunk 44 18 18 7 61 0 0 = 65271 := by decide +kernel
private theorem hTR_v41 : triRankFastB 44 60 18 18 7 = 65271 := by
  apply triRankFastB_of_chunk
  exact hTR_v41_0
private theorem hPK_v41_0 : pluckerChunk 60 18 18 7 78 1 9 cML_v41 rIL_v41 96 40 56 0 0 = (115960, 1051757) := by decide +kernel
private theorem hPK_v41_1 : pluckerChunk 60 18 18 7 78 1 9 cML_v41 rIL_v41 96 40 16 115960 1051757 = (158976, 2454306) := by decide +kernel
private theorem hPK_v41_2 : pluckerChunk 60 18 18 7 78 1 9 cML_v41 rIL_v41 96 16 0 158976 2454306 = (158976, 2454306) := by decide +kernel
private theorem hPK_v41 : pluckerUGFast 60 18 18 7 78 1 = (158976, 2454306) := by
  apply pluckerUGFast_of_chunk hMF_v41 hsB_v41 hML_v41 hRL_v41
  rw [show 18 + 78 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_v41_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_v41_1]
  exact hPK_v41_2

theorem checked41_2031 : proved 2031 2340 device41 := by
  change skewCheck 2031 2340 229 0 ⟨44, 60, 18, 18, 7, 1, 112⟩ = true
  exact skewCheck_of_vals hTS_v41 hTR_v41 hPK_z41 hPK_v41 (by decide +kernel)

def device50 : Device := ⟨⟨35, 48, 14, 14, 6, 1, 93⟩, 99, 0⟩

private def cML_z50 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_z50 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem hMF_z50 : cFastB 14 14 6 62 14 14 = 63 := by decide +kernel
private theorem hsB_z50 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_z50 : buildCMid 14 14 6 62 (nmin (48 + 1) 14) 0 = cML_z50 := by decide +kernel
private theorem hRL_z50 : buildRInf 0 63 200 1 = rIL_z50 := by decide +kernel
private theorem hPK_z50_0 : pluckerChunk 48 14 14 6 62 0 7 cML_z50 rIL_z50 63 40 36 0 0 = (62230, 537177) := by decide +kernel
private theorem hPK_z50_1 : pluckerChunk 48 14 14 6 62 0 7 cML_z50 rIL_z50 63 36 0 62230 537177 = (72429, 849039) := by decide +kernel
private theorem hPK_z50 : pluckerUGFast 48 14 14 6 62 0 = (72429, 849039) := by
  apply pluckerUGFast_of_chunk hMF_z50 hsB_z50 hML_z50 hRL_z50
  rw [show 14 + 62 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_z50_0]
  exact hPK_z50_1
private def cML_v50 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_v50 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_v50 : cFastB 14 14 6 62 14 14 = 63 := by decide +kernel
private theorem hsB_v50 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_v50 : buildCMid 14 14 6 62 (nmin (48 + 1) 14) 0 = cML_v50 := by decide +kernel
private theorem hRL_v50 : buildRInf 1 63 200 1 = rIL_v50 := by decide +kernel
private theorem hTS_v50 : triStatsFast 48 14 14 6 = (2646, 72429, 23436) := by decide +kernel
private theorem hTR_v50_0 : triRankChunk 35 14 14 6 49 0 0 = 27566 := by decide +kernel
private theorem hTR_v50 : triRankFastB 35 48 14 14 6 = 27566 := by
  apply triRankFastB_of_chunk
  exact hTR_v50_0
private theorem hPK_v50_0 : pluckerChunk 48 14 14 6 62 1 7 cML_v50 rIL_v50 63 40 36 0 0 = (58538, 596779) := by decide +kernel
private theorem hPK_v50_1 : pluckerChunk 48 14 14 6 62 1 7 cML_v50 rIL_v50 63 36 0 58538 596779 = (66238, 844996) := by decide +kernel
private theorem hPK_v50 : pluckerUGFast 48 14 14 6 62 1 = (66238, 844996) := by
  apply pluckerUGFast_of_chunk hMF_v50 hsB_v50 hML_v50 hRL_v50
  rw [show 14 + 62 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_v50_0]
  exact hPK_v50_1

theorem checked50_2901 : proved 2901 3200 device50 := by
  change skewCheck 2901 3200 99 0 ⟨35, 48, 14, 14, 6, 1, 93⟩ = true
  exact skewCheck_of_vals hTS_v50 hTR_v50 hPK_z50 hPK_v50 (by decide +kernel)


end Koala7039.Projection
