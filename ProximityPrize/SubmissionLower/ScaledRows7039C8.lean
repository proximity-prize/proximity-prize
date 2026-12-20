import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet8 : Device := ⟨⟨115, 157, 47, 47, 17, 17, 161⟩, 8500000, 17⟩

private def cML_z8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 422, 438, 453, 467, 480, 492, 503, 513, 522, 530, 537, 543, 548, 552, 555, 557]
private def rIL_z8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533]
private theorem hMF_z8 : cFastB 47 47 17 204 47 47 = 558 := by decide +kernel
private theorem hsB_z8 : Nat.sqrt 558 = 23 := by decide +kernel
private theorem hML_z8 : buildCMid 47 47 17 204 (nmin (157 + 1) 47) 0 = cML_z8 := by decide +kernel
private theorem hRL_z8 : buildRInf 17 558 200 1 = rIL_z8 := by decide +kernel
private theorem hPK_z8_0 : pluckerChunk 157 47 47 17 204 17 23 cML_z8 rIL_z8 558 40 211 0 0 = (726998, 15301157) := by decide +kernel
private theorem hPK_z8_1 : pluckerChunk 157 47 47 17 204 17 23 cML_z8 rIL_z8 558 40 171 726998 15301157 = (2862065, 92270744) := by decide +kernel
private theorem hPK_z8_2 : pluckerChunk 157 47 47 17 204 17 23 cML_z8 rIL_z8 558 40 131 2862065 92270744 = (4168225, 189212804) := by decide +kernel
private theorem hPK_z8_3 : pluckerChunk 157 47 47 17 204 17 23 cML_z8 rIL_z8 558 40 91 4168225 189212804 = (4591584, 236108132) := by decide +kernel
private theorem hPK_z8_4 : pluckerChunk 157 47 47 17 204 17 23 cML_z8 rIL_z8 558 40 51 4591584 236108132 = (4595042, 236609472) := by decide +kernel
private theorem hPK_z8_5 : pluckerChunk 157 47 47 17 204 17 23 cML_z8 rIL_z8 558 40 11 4595042 236609472 = (4595042, 236609472) := by decide +kernel
private theorem hPK_z8_6 : pluckerChunk 157 47 47 17 204 17 23 cML_z8 rIL_z8 558 11 0 4595042 236609472 = (4595042, 236609472) := by decide +kernel
private theorem hPK_z8 : pluckerUGFast 157 47 47 17 204 17 = (4595042, 236609472) := by
  apply pluckerUGFast_of_chunk hMF_z8 hsB_z8 hML_z8 hRL_z8
  rw [show 47 + 204 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_0]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_1]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_2]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_3]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_4]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_5]
  exact hPK_z8_6
private def cML_v8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 422, 438, 453, 467, 480, 492, 503, 513, 522, 530, 537, 543, 548, 552, 555, 557]
private def rIL_v8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533]
private theorem hMF_v8 : cFastB 47 47 17 204 47 47 = 558 := by decide +kernel
private theorem hsB_v8 : Nat.sqrt 558 = 23 := by decide +kernel
private theorem hML_v8 : buildCMid 47 47 17 204 (nmin (157 + 1) 47) 0 = cML_v8 := by decide +kernel
private theorem hRL_v8 : buildRInf 17 558 200 1 = rIL_v8 := by decide +kernel
private theorem hTS_v8 : triStatsFast 157 47 47 17 = (75051, 6743523, 2211642) := by decide +kernel
private theorem hTR_v8_0 : triRankChunk 115 47 47 17 80 78 0 = 532659 := by decide +kernel
private theorem hTR_v8_1 : triRankChunk 115 47 47 17 78 0 532659 = 2531832 := by decide +kernel
private theorem hTR_v8 : triRankFastB 115 157 47 47 17 = 2531832 := by
  apply triRankFastB_of_chunk
  rw [show 157 + 1 = 80 + 78 by decide, triRankChunk_add, Nat.zero_add, hTR_v8_0]
  exact hTR_v8_1
private theorem hPK_v8_0 : pluckerChunk 157 47 47 17 204 17 23 cML_v8 rIL_v8 558 40 211 0 0 = (726998, 15301157) := by decide +kernel
private theorem hPK_v8_1 : pluckerChunk 157 47 47 17 204 17 23 cML_v8 rIL_v8 558 40 171 726998 15301157 = (2862065, 92270744) := by decide +kernel
private theorem hPK_v8_2 : pluckerChunk 157 47 47 17 204 17 23 cML_v8 rIL_v8 558 40 131 2862065 92270744 = (4168225, 189212804) := by decide +kernel
private theorem hPK_v8_3 : pluckerChunk 157 47 47 17 204 17 23 cML_v8 rIL_v8 558 40 91 4168225 189212804 = (4591584, 236108132) := by decide +kernel
private theorem hPK_v8_4 : pluckerChunk 157 47 47 17 204 17 23 cML_v8 rIL_v8 558 40 51 4591584 236108132 = (4595042, 236609472) := by decide +kernel
private theorem hPK_v8_5 : pluckerChunk 157 47 47 17 204 17 23 cML_v8 rIL_v8 558 40 11 4595042 236609472 = (4595042, 236609472) := by decide +kernel
private theorem hPK_v8_6 : pluckerChunk 157 47 47 17 204 17 23 cML_v8 rIL_v8 558 11 0 4595042 236609472 = (4595042, 236609472) := by decide +kernel
private theorem hPK_v8 : pluckerUGFast 157 47 47 17 204 17 = (4595042, 236609472) := by
  apply pluckerUGFast_of_chunk hMF_v8 hsB_v8 hML_v8 hRL_v8
  rw [show 47 + 204 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_0]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_1]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_2]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_3]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_4]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_5]
  exact hPK_v8_6

theorem entry8_2601 : proved 2601 2750 sheet8 := by
  change skewCheck 2601 2750 8500000 17 ⟨115, 157, 47, 47, 17, 17, 161⟩ = true
  exact skewCheck_of_vals hTS_v8 hTR_v8 hPK_z8 hPK_v8 (by decide +kernel)

def sheet36 : Device := ⟨⟨81, 111, 32, 32, 13, 22, 699⟩, 239, 3⟩

private def cML_z36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_z36 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271]
private theorem hMF_z36 : cFastB 32 32 13 143 32 32 = 280 := by decide +kernel
private theorem hsB_z36 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_z36 : buildCMid 32 32 13 143 (nmin (111 + 1) 32) 0 = cML_z36 := by decide +kernel
private theorem hRL_z36 : buildRInf 3 280 200 1 = rIL_z36 := by decide +kernel
private theorem hPK_z36_0 : pluckerChunk 111 32 32 13 143 3 16 cML_z36 rIL_z36 280 40 135 0 0 = (486504, 3763552) := by decide +kernel
private theorem hPK_z36_1 : pluckerChunk 111 32 32 13 143 3 16 cML_z36 rIL_z36 280 40 95 486504 3763552 = (1214124, 24923371) := by decide +kernel
private theorem hPK_z36_2 : pluckerChunk 111 32 32 13 143 3 16 cML_z36 rIL_z36 280 40 55 1214124 24923371 = (1496770, 43475755) := by decide +kernel
private theorem hPK_z36_3 : pluckerChunk 111 32 32 13 143 3 16 cML_z36 rIL_z36 280 40 15 1496770 43475755 = (1506334, 44387958) := by decide +kernel
private theorem hPK_z36_4 : pluckerChunk 111 32 32 13 143 3 16 cML_z36 rIL_z36 280 15 0 1506334 44387958 = (1506334, 44387958) := by decide +kernel
private theorem hPK_z36 : pluckerUGFast 111 32 32 13 143 3 = (1506334, 44387958) := by
  apply pluckerUGFast_of_chunk hMF_z36 hsB_z36 hML_z36 hRL_z36
  rw [show 32 + 143 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_z36_0]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_z36_1]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_z36_2]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_z36_3]
  exact hPK_z36_4
private def cML_v36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_v36 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem hMF_v36 : cFastB 32 32 13 143 32 32 = 280 := by decide +kernel
private theorem hsB_v36 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_v36 : buildCMid 32 32 13 143 (nmin (111 + 1) 32) 0 = cML_v36 := by decide +kernel
private theorem hRL_v36 : buildRInf 22 280 200 1 = rIL_v36 := by decide +kernel
private theorem hTS_v36 : triStatsFast 111 32 32 13 = (26880, 1699950, 547260) := by decide +kernel
private theorem hTR_v36_0 : triRankChunk 81 32 32 13 80 32 0 = 376634 := by decide +kernel
private theorem hTR_v36_1 : triRankChunk 81 32 32 13 32 0 376634 = 641164 := by decide +kernel
private theorem hTR_v36 : triRankFastB 81 111 32 32 13 = 641164 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_v36_0]
  exact hTR_v36_1
private theorem hPK_v36_0 : pluckerChunk 111 32 32 13 143 22 16 cML_v36 rIL_v36 280 40 135 0 0 = (381560, 10405514) := by decide +kernel
private theorem hPK_v36_1 : pluckerChunk 111 32 32 13 143 22 16 cML_v36 rIL_v36 280 40 95 381560 10405514 = (850560, 34456514) := by decide +kernel
private theorem hPK_v36_2 : pluckerChunk 111 32 32 13 143 22 16 cML_v36 rIL_v36 280 40 55 850560 34456514 = (920445, 40270701) := by decide +kernel
private theorem hPK_v36_3 : pluckerChunk 111 32 32 13 143 22 16 cML_v36 rIL_v36 280 40 15 920445 40270701 = (920445, 40270701) := by decide +kernel
private theorem hPK_v36_4 : pluckerChunk 111 32 32 13 143 22 16 cML_v36 rIL_v36 280 15 0 920445 40270701 = (920445, 40270701) := by decide +kernel
private theorem hPK_v36 : pluckerUGFast 111 32 32 13 143 22 = (920445, 40270701) := by
  apply pluckerUGFast_of_chunk hMF_v36 hsB_v36 hML_v36 hRL_v36
  rw [show 32 + 143 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_v36_0]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_v36_1]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_v36_2]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_v36_3]
  exact hPK_v36_4

theorem entry36_2341 : proved 2341 2600 sheet36 := by
  change skewCheck 2341 2600 239 3 ⟨81, 111, 32, 32, 13, 22, 699⟩ = true
  exact skewCheck_of_vals hTS_v36 hTR_v36 hPK_z36 hPK_v36 (by decide +kernel)

def sheet64 : Device := ⟨⟨74, 101, 31, 31, 13, 15, 94⟩, 279, 1⟩

private def cML_z64 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_z64 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem hMF_z64 : cFastB 31 31 13 132 31 31 = 266 := by decide +kernel
private theorem hsB_z64 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem hML_z64 : buildCMid 31 31 13 132 (nmin (101 + 1) 31) 0 = cML_z64 := by decide +kernel
private theorem hRL_z64 : buildRInf 1 266 200 1 = rIL_z64 := by decide +kernel
private theorem hPK_z64_0 : pluckerChunk 101 31 31 13 132 1 16 cML_z64 rIL_z64 266 40 123 0 0 = (436234, 2462535) := by decide +kernel
private theorem hPK_z64_1 : pluckerChunk 101 31 31 13 132 1 16 cML_z64 rIL_z64 266 40 83 436234 2462535 = (1061615, 18455467) := by decide +kernel
private theorem hPK_z64_2 : pluckerChunk 101 31 31 13 132 1 16 cML_z64 rIL_z64 266 40 43 1061615 18455467 = (1270010, 31119945) := by decide +kernel
private theorem hPK_z64_3 : pluckerChunk 101 31 31 13 132 1 16 cML_z64 rIL_z64 266 40 3 1270010 31119945 = (1272385, 31334828) := by decide +kernel
private theorem hPK_z64_4 : pluckerChunk 101 31 31 13 132 1 16 cML_z64 rIL_z64 266 3 0 1272385 31334828 = (1272385, 31334828) := by decide +kernel
private theorem hPK_z64 : pluckerUGFast 101 31 31 13 132 1 = (1272385, 31334828) := by
  apply pluckerUGFast_of_chunk hMF_z64 hsB_z64 hML_z64 hRL_z64
  rw [show 31 + 132 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_z64_0]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_z64_1]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_z64_2]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_z64_3]
  exact hPK_z64_4
private def cML_v64 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_v64 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265]
private theorem hMF_v64 : cFastB 31 31 13 132 31 31 = 266 := by decide +kernel
private theorem hsB_v64 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem hML_v64 : buildCMid 31 31 13 132 (nmin (101 + 1) 31) 0 = cML_v64 := by decide +kernel
private theorem hRL_v64 : buildRInf 15 266 200 1 = rIL_v64 := by decide +kernel
private theorem hTS_v64 : triStatsFast 101 31 31 13 = (23009, 1334123, 454538) := by decide +kernel
private theorem hTR_v64_0 : triRankChunk 74 31 31 13 80 22 0 = 388353 := by decide +kernel
private theorem hTR_v64_1 : triRankChunk 74 31 31 13 22 0 388353 = 499146 := by decide +kernel
private theorem hTR_v64 : triRankFastB 74 101 31 31 13 = 499146 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_v64_0]
  exact hTR_v64_1
private theorem hPK_v64_0 : pluckerChunk 101 31 31 13 132 15 16 cML_v64 rIL_v64 266 40 123 0 0 = (357779, 7334871) := by decide +kernel
private theorem hPK_v64_1 : pluckerChunk 101 31 31 13 132 15 16 cML_v64 rIL_v64 266 40 83 357779 7334871 = (768099, 25724411) := by decide +kernel
private theorem hPK_v64_2 : pluckerChunk 101 31 31 13 132 15 16 cML_v64 rIL_v64 266 40 43 768099 25724411 = (816564, 29409661) := by decide +kernel
private theorem hPK_v64_3 : pluckerChunk 101 31 31 13 132 15 16 cML_v64 rIL_v64 266 40 3 816564 29409661 = (816564, 29409661) := by decide +kernel
private theorem hPK_v64_4 : pluckerChunk 101 31 31 13 132 15 16 cML_v64 rIL_v64 266 3 0 816564 29409661 = (816564, 29409661) := by decide +kernel
private theorem hPK_v64 : pluckerUGFast 101 31 31 13 132 15 = (816564, 29409661) := by
  apply pluckerUGFast_of_chunk hMF_v64 hsB_v64 hML_v64 hRL_v64
  rw [show 31 + 132 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_v64_0]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_v64_1]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_v64_2]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_v64_3]
  exact hPK_v64_4

theorem entry64_2751 : proved 2751 2900 sheet64 := by
  change skewCheck 2751 2900 279 1 ⟨74, 101, 31, 31, 13, 15, 94⟩ = true
  exact skewCheck_of_vals hTS_v64 hTR_v64 hPK_z64 hPK_v64 (by decide +kernel)

def sheet92 : Device := ⟨⟨63, 86, 25, 25, 10, 17, 207⟩, 233, 0⟩

private def cML_z92 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_z92 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169]
private theorem hMF_z92 : cFastB 25 25 10 111 25 25 = 176 := by decide +kernel
private theorem hsB_z92 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem hML_z92 : buildCMid 25 25 10 111 (nmin (86 + 1) 25) 0 = cML_z92 := by decide +kernel
private theorem hRL_z92 : buildRInf 0 176 200 1 = rIL_z92 := by decide +kernel
private theorem hPK_z92_0 : pluckerChunk 86 25 25 10 111 0 13 cML_z92 rIL_z92 176 40 96 0 0 = (293324, 1617390) := by decide +kernel
private theorem hPK_z92_1 : pluckerChunk 86 25 25 10 111 0 13 cML_z92 rIL_z92 176 40 56 293324 1617390 = (593712, 10224852) := by decide +kernel
private theorem hPK_z92_2 : pluckerChunk 86 25 25 10 111 0 13 cML_z92 rIL_z92 176 40 16 593712 10224852 = (642515, 13157639) := by decide +kernel
private theorem hPK_z92_3 : pluckerChunk 86 25 25 10 111 0 13 cML_z92 rIL_z92 176 16 0 642515 13157639 = (642515, 13157639) := by decide +kernel
private theorem hPK_z92 : pluckerUGFast 86 25 25 10 111 0 = (642515, 13157639) := by
  apply pluckerUGFast_of_chunk hMF_z92 hsB_z92 hML_z92 hRL_z92
  rw [show 25 + 111 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_z92_0]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_z92_1]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_z92_2]
  exact hPK_z92_3
private def cML_v92 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_v92 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem hMF_v92 : cFastB 25 25 10 111 25 25 = 176 := by decide +kernel
private theorem hsB_v92 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem hML_v92 : buildCMid 25 25 10 111 (nmin (86 + 1) 25) 0 = cML_v92 := by decide +kernel
private theorem hRL_v92 : buildRInf 17 176 200 1 = rIL_v92 := by decide +kernel
private theorem hTS_v92 : triStatsFast 86 25 25 10 = (13112, 643016, 207570) := by decide +kernel
private theorem hTR_v92_0 : triRankChunk 63 25 25 10 80 7 0 = 240011 := by decide +kernel
private theorem hTR_v92_1 : triRankChunk 63 25 25 10 7 0 240011 = 244925 := by decide +kernel
private theorem hTR_v92 : triRankFastB 63 86 25 25 10 = 244925 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_v92_0]
  exact hTR_v92_1
private theorem hPK_v92_0 : pluckerChunk 86 25 25 10 111 17 13 cML_v92 rIL_v92 176 40 96 0 0 = (213119, 5179198) := by decide +kernel
private theorem hPK_v92_1 : pluckerChunk 86 25 25 10 111 17 13 cML_v92 rIL_v92 176 40 56 213119 5179198 = (349234, 11843637) := by decide +kernel
private theorem hPK_v92_2 : pluckerChunk 86 25 25 10 111 17 13 cML_v92 rIL_v92 176 40 16 349234 11843637 = (349515, 11866227) := by decide +kernel
private theorem hPK_v92_3 : pluckerChunk 86 25 25 10 111 17 13 cML_v92 rIL_v92 176 16 0 349515 11866227 = (349515, 11866227) := by decide +kernel
private theorem hPK_v92 : pluckerUGFast 86 25 25 10 111 17 = (349515, 11866227) := by
  apply pluckerUGFast_of_chunk hMF_v92 hsB_v92 hML_v92 hRL_v92
  rw [show 25 + 111 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_v92_0]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_v92_1]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_v92_2]
  exact hPK_v92_3

theorem entry92_2601 : proved 2601 2750 sheet92 := by
  change skewCheck 2601 2750 233 0 ⟨63, 86, 25, 25, 10, 17, 207⟩ = true
  exact skewCheck_of_vals hTS_v92 hTR_v92 hPK_z92 hPK_v92 (by decide +kernel)

def sheet120 : Device := ⟨⟨56, 77, 22, 22, 7, 2, 107⟩, 8500000, 7⟩

private def cML_z120 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 100, 107, 113, 118, 122, 125, 127]
private def rIL_z120 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem hMF_z120 : cFastB 22 22 7 99 22 22 = 128 := by decide +kernel
private theorem hsB_z120 : Nat.sqrt 128 = 11 := by decide +kernel
private theorem hML_z120 : buildCMid 22 22 7 99 (nmin (77 + 1) 22) 0 = cML_z120 := by decide +kernel
private theorem hRL_z120 : buildRInf 7 128 200 1 = rIL_z120 := by decide +kernel
private theorem hPK_z120_0 : pluckerChunk 77 22 22 7 99 7 11 cML_z120 rIL_z120 128 40 81 0 0 = (173752, 2672797) := by decide +kernel
private theorem hPK_z120_1 : pluckerChunk 77 22 22 7 99 7 11 cML_z120 rIL_z120 128 40 41 173752 2672797 = (271536, 6733639) := by decide +kernel
private theorem hPK_z120_2 : pluckerChunk 77 22 22 7 99 7 11 cML_z120 rIL_z120 128 40 1 271536 6733639 = (271695, 6745155) := by decide +kernel
private theorem hPK_z120_3 : pluckerChunk 77 22 22 7 99 7 11 cML_z120 rIL_z120 128 1 0 271695 6745155 = (271695, 6745155) := by decide +kernel
private theorem hPK_z120 : pluckerUGFast 77 22 22 7 99 7 = (271695, 6745155) := by
  apply pluckerUGFast_of_chunk hMF_z120 hsB_z120 hML_z120 hRL_z120
  rw [show 22 + 99 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_z120_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_z120_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_z120_2]
  exact hPK_z120_3
private def cML_v120 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 100, 107, 113, 118, 122, 125, 127]
private def rIL_v120 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem hMF_v120 : cFastB 22 22 7 99 22 22 = 128 := by decide +kernel
private theorem hsB_v120 : Nat.sqrt 128 = 11 := by decide +kernel
private theorem hML_v120 : buildCMid 22 22 7 99 (nmin (77 + 1) 22) 0 = cML_v120 := by decide +kernel
private theorem hRL_v120 : buildRInf 2 128 200 1 = rIL_v120 := by decide +kernel
private theorem hTS_v120 : triStatsFast 77 22 22 7 = (8576, 375648, 115332) := by decide +kernel
private theorem hTR_v120_0 : triRankChunk 56 22 22 7 78 0 0 = 141968 := by decide +kernel
private theorem hTR_v120 : triRankFastB 56 77 22 22 7 = 141968 := by
  apply triRankFastB_of_chunk
  exact hTR_v120_0
private theorem hPK_v120_0 : pluckerChunk 77 22 22 7 99 2 11 cML_v120 rIL_v120 128 40 81 0 0 = (194535, 1833981) := by decide +kernel
private theorem hPK_v120_1 : pluckerChunk 77 22 22 7 99 2 11 cML_v120 rIL_v120 128 40 41 194535 1833981 = (329933, 6654603) := by decide +kernel
private theorem hPK_v120_2 : pluckerChunk 77 22 22 7 99 2 11 cML_v120 rIL_v120 128 40 1 329933 6654603 = (333972, 6915631) := by decide +kernel
private theorem hPK_v120_3 : pluckerChunk 77 22 22 7 99 2 11 cML_v120 rIL_v120 128 1 0 333972 6915631 = (333972, 6915631) := by decide +kernel
private theorem hPK_v120 : pluckerUGFast 77 22 22 7 99 2 = (333972, 6915631) := by
  apply pluckerUGFast_of_chunk hMF_v120 hsB_v120 hML_v120 hRL_v120
  rw [show 22 + 99 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_v120_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_v120_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_v120_2]
  exact hPK_v120_3

theorem entry120_2901 : proved 2901 3200 sheet120 := by
  change skewCheck 2901 3200 8500000 7 ⟨56, 77, 22, 22, 7, 2, 107⟩ = true
  exact skewCheck_of_vals hTS_v120 hTR_v120 hPK_z120 hPK_v120 (by decide +kernel)

def sheet148 : Device := ⟨⟨47, 64, 20, 20, 8, 5, 77⟩, 229, 0⟩

private def cML_z148 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_z148 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem hMF_z148 : cFastB 20 20 8 84 20 20 = 117 := by decide +kernel
private theorem hsB_z148 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem hML_z148 : buildCMid 20 20 8 84 (nmin (64 + 1) 20) 0 = cML_z148 := by decide +kernel
private theorem hRL_z148 : buildRInf 0 117 200 1 = rIL_z148 := by decide +kernel
private theorem hPK_z148_0 : pluckerChunk 64 20 20 8 84 0 10 cML_z148 rIL_z148 117 40 64 0 0 = (153182, 1041624) := by decide +kernel
private theorem hPK_z148_1 : pluckerChunk 64 20 20 8 84 0 10 cML_z148 rIL_z148 117 40 24 153182 1041624 = (236558, 3566841) := by decide +kernel
private theorem hPK_z148_2 : pluckerChunk 64 20 20 8 84 0 10 cML_z148 rIL_z148 117 24 0 236558 3566841 = (236727, 3576883) := by decide +kernel
private theorem hPK_z148 : pluckerUGFast 64 20 20 8 84 0 = (236727, 3576883) := by
  apply pluckerUGFast_of_chunk hMF_z148 hsB_z148 hML_z148 hRL_z148
  rw [show 20 + 84 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_z148_0]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_z148_1]
  exact hPK_z148_2
private def cML_v148 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_v148 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111]
private theorem hMF_v148 : cFastB 20 20 8 84 20 20 = 117 := by decide +kernel
private theorem hsB_v148 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem hML_v148 : buildCMid 20 20 8 84 (nmin (64 + 1) 20) 0 = cML_v148 := by decide +kernel
private theorem hRL_v148 : buildRInf 5 117 200 1 = rIL_v148 := by decide +kernel
private theorem hTS_v148 : triStatsFast 64 20 20 8 = (6435, 236886, 81072) := by decide +kernel
private theorem hTR_v148_0 : triRankChunk 47 20 20 8 65 0 0 = 89312 := by decide +kernel
private theorem hTR_v148 : triRankFastB 47 64 20 20 8 = 89312 := by
  apply triRankFastB_of_chunk
  exact hTR_v148_0
private theorem hPK_v148_0 : pluckerChunk 64 20 20 8 84 5 10 cML_v148 rIL_v148 117 40 64 0 0 = (130305, 1758006) := by decide +kernel
private theorem hPK_v148_1 : pluckerChunk 64 20 20 8 84 5 10 cML_v148 rIL_v148 117 40 24 130305 1758006 = (176914, 3477587) := by decide +kernel
private theorem hPK_v148_2 : pluckerChunk 64 20 20 8 84 5 10 cML_v148 rIL_v148 117 24 0 176914 3477587 = (176914, 3477587) := by decide +kernel
private theorem hPK_v148 : pluckerUGFast 64 20 20 8 84 5 = (176914, 3477587) := by
  apply pluckerUGFast_of_chunk hMF_v148 hsB_v148 hML_v148 hRL_v148
  rw [show 20 + 84 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_v148_0]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_v148_1]
  exact hPK_v148_2

theorem entry148_2751 : proved 2751 2900 sheet148 := by
  change skewCheck 2751 2900 229 0 ⟨47, 64, 20, 20, 8, 5, 77⟩ = true
  exact skewCheck_of_vals hTS_v148 hTR_v148 hPK_z148 hPK_v148 (by decide +kernel)

def sheet176 : Device := ⟨⟨40, 55, 16, 16, 6, 1, 141⟩, 139, 0⟩

private def cML_z176 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_z176 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem hMF_z176 : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem hsB_z176 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem hML_z176 : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_z176 := by decide +kernel
private theorem hRL_z176 : buildRInf 0 77 200 1 = rIL_z176 := by decide +kernel
private theorem hPK_z176_0 : pluckerChunk 55 16 16 6 71 0 8 cML_z176 rIL_z176 77 40 47 0 0 = (89603, 733096) := by decide +kernel
private theorem hPK_z176_1 : pluckerChunk 55 16 16 6 71 0 8 cML_z176 rIL_z176 77 40 7 89603 733096 = (115747, 1547490) := by decide +kernel
private theorem hPK_z176_2 : pluckerChunk 55 16 16 6 71 0 8 cML_z176 rIL_z176 77 7 0 115747 1547490 = (115747, 1547490) := by decide +kernel
private theorem hPK_z176 : pluckerUGFast 55 16 16 6 71 0 = (115747, 1547490) := by
  apply pluckerUGFast_of_chunk hMF_z176 hsB_z176 hML_z176 hRL_z176
  rw [show 16 + 71 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_z176_0]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_z176_1]
  exact hPK_z176_2
private def cML_v176 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_v176 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_v176 : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem hsB_v176 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem hML_v176 : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_v176 := by decide +kernel
private theorem hRL_v176 : buildRInf 1 77 200 1 = rIL_v176 := by decide +kernel
private theorem hTS_v176 : triStatsFast 55 16 16 6 = (3696, 115885, 36890) := by decide +kernel
private theorem hTR_v176_0 : triRankChunk 40 16 16 6 56 0 0 = 43771 := by decide +kernel
private theorem hTR_v176 : triRankFastB 40 55 16 16 6 = 43771 := by
  apply triRankFastB_of_chunk
  exact hTR_v176_0
private theorem hPK_v176_0 : pluckerChunk 55 16 16 6 71 1 8 cML_v176 rIL_v176 77 40 47 0 0 = (85373, 835473) := by decide +kernel
private theorem hPK_v176_1 : pluckerChunk 55 16 16 6 71 1 8 cML_v176 rIL_v176 77 40 7 85373 835473 = (106863, 1540959) := by decide +kernel
private theorem hPK_v176_2 : pluckerChunk 55 16 16 6 71 1 8 cML_v176 rIL_v176 77 7 0 106863 1540959 = (106863, 1540959) := by decide +kernel
private theorem hPK_v176 : pluckerUGFast 55 16 16 6 71 1 = (106863, 1540959) := by
  apply pluckerUGFast_of_chunk hMF_v176 hsB_v176 hML_v176 hRL_v176
  rw [show 16 + 71 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_v176_0]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_v176_1]
  exact hPK_v176_2

theorem entry176_2341 : proved 2341 2600 sheet176 := by
  change skewCheck 2341 2600 139 0 ⟨40, 55, 16, 16, 6, 1, 141⟩ = true
  exact skewCheck_of_vals hTS_v176 hTR_v176 hPK_z176 hPK_v176 (by decide +kernel)

def sheet204 : Device := ⟨⟨33, 45, 12, 12, 4, 0, 168⟩, 319, 0⟩

private def cML_z204 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_z204 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_z204 : cFastB 12 12 4 57 12 12 = 45 := by decide +kernel
private theorem hsB_z204 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem hML_z204 : buildCMid 12 12 4 57 (nmin (45 + 1) 12) 0 = cML_z204 := by decide +kernel
private theorem hRL_z204 : buildRInf 0 45 200 1 = rIL_z204 := by decide +kernel
private theorem hPK_z204_0 : pluckerChunk 45 12 12 4 57 0 6 cML_z204 rIL_z204 45 40 29 0 0 = (41576, 390528) := by decide +kernel
private theorem hPK_z204_1 : pluckerChunk 45 12 12 4 57 0 6 cML_z204 rIL_z204 45 29 0 41576 390528 = (45591, 517846) := by decide +kernel
private theorem hPK_z204 : pluckerUGFast 45 12 12 4 57 0 = (45591, 517846) := by
  apply pluckerUGFast_of_chunk hMF_z204 hsB_z204 hML_z204 hRL_z204
  rw [show 12 + 57 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_z204_0]
  exact hPK_z204_1
private def cML_v204 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_v204 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_v204 : cFastB 12 12 4 57 12 12 = 45 := by decide +kernel
private theorem hsB_v204 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem hML_v204 : buildCMid 12 12 4 57 (nmin (45 + 1) 12) 0 = cML_v204 := by decide +kernel
private theorem hRL_v204 : buildRInf 0 45 200 1 = rIL_v204 := by decide +kernel
private theorem hTS_v204 : triStatsFast 45 12 12 4 = (1800, 45705, 13210) := by decide +kernel
private theorem hTR_v204_0 : triRankChunk 33 12 12 4 46 0 0 = 18115 := by decide +kernel
private theorem hTR_v204 : triRankFastB 33 45 12 12 4 = 18115 := by
  apply triRankFastB_of_chunk
  exact hTR_v204_0
private theorem hPK_v204_0 : pluckerChunk 45 12 12 4 57 0 6 cML_v204 rIL_v204 45 40 29 0 0 = (41576, 390528) := by decide +kernel
private theorem hPK_v204_1 : pluckerChunk 45 12 12 4 57 0 6 cML_v204 rIL_v204 45 29 0 41576 390528 = (45591, 517846) := by decide +kernel
private theorem hPK_v204 : pluckerUGFast 45 12 12 4 57 0 = (45591, 517846) := by
  apply pluckerUGFast_of_chunk hMF_v204 hsB_v204 hML_v204 hRL_v204
  rw [show 12 + 57 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_v204_0]
  exact hPK_v204_1

theorem entry204_2601 : proved 2601 2750 sheet204 := by
  change skewCheck 2601 2750 319 0 ⟨33, 45, 12, 12, 4, 0, 168⟩ = true
  exact skewCheck_of_vals hTS_v204 hTR_v204 hPK_z204 hPK_v204 (by decide +kernel)

def sheet232 : Device := ⟨⟨26, 36, 10, 10, 4, 0, 87⟩, 319, 0⟩

private def cML_z232 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 29, 32, 34]
private def rIL_z232 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem hMF_z232 : cFastB 10 10 4 46 10 10 = 35 := by decide +kernel
private theorem hsB_z232 : Nat.sqrt 35 = 5 := by decide +kernel
private theorem hML_z232 : buildCMid 10 10 4 46 (nmin (36 + 1) 10) 0 = cML_z232 := by decide +kernel
private theorem hRL_z232 : buildRInf 0 35 200 1 = rIL_z232 := by decide +kernel
private theorem hPK_z232_0 : pluckerChunk 36 10 10 4 46 0 5 cML_z232 rIL_z232 35 40 16 0 0 = (22586, 199580) := by decide +kernel
private theorem hPK_z232_1 : pluckerChunk 36 10 10 4 46 0 5 cML_z232 rIL_z232 35 16 0 22586 199580 = (22855, 207836) := by decide +kernel
private theorem hPK_z232 : pluckerUGFast 36 10 10 4 46 0 = (22855, 207836) := by
  apply pluckerUGFast_of_chunk hMF_z232 hsB_z232 hML_z232 hRL_z232
  rw [show 10 + 46 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_z232_0]
  exact hPK_z232_1
private def cML_v232 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 29, 32, 34]
private def rIL_v232 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem hMF_v232 : cFastB 10 10 4 46 10 10 = 35 := by decide +kernel
private theorem hsB_v232 : Nat.sqrt 35 = 5 := by decide +kernel
private theorem hML_v232 : buildCMid 10 10 4 46 (nmin (36 + 1) 10) 0 = cML_v232 := by decide +kernel
private theorem hRL_v232 : buildRInf 0 35 200 1 = rIL_v232 := by decide +kernel
private theorem hTS_v232 : triStatsFast 36 10 10 4 = (1120, 22855, 6990) := by decide +kernel
private theorem hTR_v232_0 : triRankChunk 26 10 10 4 37 0 0 = 8700 := by decide +kernel
private theorem hTR_v232 : triRankFastB 26 36 10 10 4 = 8700 := by
  apply triRankFastB_of_chunk
  exact hTR_v232_0
private theorem hPK_v232_0 : pluckerChunk 36 10 10 4 46 0 5 cML_v232 rIL_v232 35 40 16 0 0 = (22586, 199580) := by decide +kernel
private theorem hPK_v232_1 : pluckerChunk 36 10 10 4 46 0 5 cML_v232 rIL_v232 35 16 0 22586 199580 = (22855, 207836) := by decide +kernel
private theorem hPK_v232 : pluckerUGFast 36 10 10 4 46 0 = (22855, 207836) := by
  apply pluckerUGFast_of_chunk hMF_v232 hsB_v232 hML_v232 hRL_v232
  rw [show 10 + 46 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_v232_0]
  exact hPK_v232_1

theorem entry232_3201 : proved 3201 3429 sheet232 := by
  change skewCheck 3201 3429 319 0 ⟨26, 36, 10, 10, 4, 0, 87⟩ = true
  exact skewCheck_of_vals hTS_v232 hTR_v232 hPK_z232 hPK_v232 (by decide +kernel)


end Koala7039.Projection.Cases
