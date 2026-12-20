import ProximityPrize.SubmissionLower.ProjectionRule7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 24000
namespace Koala7039.Projection
open Koala7000.MiddleBanks
def device3 : Device := ⟨⟨125, 171, 50, 50, 21, 29, 313⟩, 25000000, 21⟩

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 450, 470, 489, 507, 524, 540, 555, 569, 582, 594, 605, 615, 624, 632, 639, 645, 650, 654, 657, 659]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639]
private theorem hMF_z3 : cFastB 50 50 21 221 50 50 = 660 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 660 = 25 := by decide +kernel
private theorem hML_z3 : buildCMid 50 50 21 221 (nmin (171 + 1) 50) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 21 660 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 171 50 50 21 221 21 25 cML_z3 rIL_z3 660 40 231 0 0 = (788151, 19721805) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 171 50 50 21 221 21 25 cML_z3 rIL_z3 660 40 191 788151 19721805 = (3527713, 124134248) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 171 50 50 21 221 21 25 cML_z3 rIL_z3 660 40 151 3527713 124134248 = (5373913, 263734848) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 171 50 50 21 221 21 25 cML_z3 rIL_z3 660 40 111 5373913 263734848 = (6164738, 353636130) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 171 50 50 21 221 21 25 cML_z3 rIL_z3 660 40 71 6164738 353636130 = (6213628, 360791378) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 171 50 50 21 221 21 25 cML_z3 rIL_z3 660 40 31 6213628 360791378 = (6213628, 360791378) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 171 50 50 21 221 21 25 cML_z3 rIL_z3 660 31 0 6213628 360791378 = (6213628, 360791378) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 171 50 50 21 221 21 = (6213628, 360791378) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 50 + 221 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  exact hPK_z3_6
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 450, 470, 489, 507, 524, 540, 555, 569, 582, 594, 605, 615, 624, 632, 639, 645, 650, 654, 657, 659]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631]
private theorem hMF_v3 : cFastB 50 50 21 221 50 50 = 660 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 660 = 25 := by decide +kernel
private theorem hML_v3 : buildCMid 50 50 21 221 (nmin (171 + 1) 50) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 29 660 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 171 50 50 21 = (97020, 9469955, 3107863) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 125 50 50 21 80 92 0 = 554323 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 125 50 50 21 80 12 554323 = 3514167 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 125 50 50 21 12 0 3514167 = 3556664 := by decide +kernel
private theorem hTR_v3 : triRankFastB 125 171 50 50 21 = 3556664 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 171 50 50 21 221 29 25 cML_v3 rIL_v3 660 40 231 0 0 = (740551, 24457501) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 171 50 50 21 221 29 25 cML_v3 rIL_v3 660 40 191 740551 24457501 = (3275670, 141508746) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 171 50 50 21 221 29 25 cML_v3 rIL_v3 660 40 151 3275670 141508746 = (4906470, 277849546) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 171 50 50 21 221 29 25 cML_v3 rIL_v3 660 40 111 4906470 277849546 = (5487831, 348061193) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 171 50 50 21 221 29 25 cML_v3 rIL_v3 660 40 71 5487831 348061193 = (5498415, 349696653) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 171 50 50 21 221 29 25 cML_v3 rIL_v3 660 40 31 5498415 349696653 = (5498415, 349696653) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 171 50 50 21 221 29 25 cML_v3 rIL_v3 660 31 0 5498415 349696653 = (5498415, 349696653) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 171 50 50 21 221 29 = (5498415, 349696653) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 50 + 221 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  exact hPK_v3_6

theorem checked3_2341 : proved 2341 2600 device3 := by
  change skewCheck 2341 2600 25000000 21 ⟨125, 171, 50, 50, 21, 29, 313⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

def device12 : Device := ⟨⟨87, 119, 35, 35, 13, 10, 152⟩, 8500000, 13⟩

private def cML_z12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 244, 256, 267, 277, 286, 294, 301, 307, 312, 316, 319, 321]
private def rIL_z12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303]
private theorem hMF_z12 : cFastB 35 35 13 154 35 35 = 322 := by decide +kernel
private theorem hsB_z12 : Nat.sqrt 322 = 17 := by decide +kernel
private theorem hML_z12 : buildCMid 35 35 13 154 (nmin (119 + 1) 35) 0 = cML_z12 := by decide +kernel
private theorem hRL_z12 : buildRInf 13 322 200 1 = rIL_z12 := by decide +kernel
private theorem hPK_z12_0 : pluckerChunk 119 35 35 13 154 13 17 cML_z12 rIL_z12 322 40 149 0 0 = (495281, 8743459) := by decide +kernel
private theorem hPK_z12_1 : pluckerChunk 119 35 35 13 154 13 17 cML_z12 rIL_z12 322 40 109 495281 8743459 = (1268596, 40079316) := by decide +kernel
private theorem hPK_z12_2 : pluckerChunk 119 35 35 13 154 13 17 cML_z12 rIL_z12 322 40 69 1268596 40079316 = (1529117, 60091142) := by decide +kernel
private theorem hPK_z12_3 : pluckerChunk 119 35 35 13 154 13 17 cML_z12 rIL_z12 322 40 29 1529117 60091142 = (1530947, 60290758) := by decide +kernel
private theorem hPK_z12_4 : pluckerChunk 119 35 35 13 154 13 17 cML_z12 rIL_z12 322 29 0 1530947 60290758 = (1530947, 60290758) := by decide +kernel
private theorem hPK_z12 : pluckerUGFast 119 35 35 13 154 13 = (1530947, 60290758) := by
  apply pluckerUGFast_of_chunk hMF_z12 hsB_z12 hML_z12 hRL_z12
  rw [show 35 + 154 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_z12_0]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_z12_1]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_z12_2]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_z12_3]
  exact hPK_z12_4
private def cML_v12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 244, 256, 267, 277, 286, 294, 301, 307, 312, 316, 319, 321]
private def rIL_v12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319]
private theorem hMF_v12 : cFastB 35 35 13 154 35 35 = 322 := by decide +kernel
private theorem hsB_v12 : Nat.sqrt 322 = 17 := by decide +kernel
private theorem hML_v12 : buildCMid 35 35 13 154 (nmin (119 + 1) 35) 0 = cML_v12 := by decide +kernel
private theorem hRL_v12 : buildRInf 10 322 200 1 = rIL_v12 := by decide +kernel
private theorem hTS_v12 : triStatsFast 119 35 35 13 = (33005, 2242891, 726082) := by decide +kernel
private theorem hTR_v12_0 : triRankChunk 87 35 35 13 80 40 0 = 409293 := by decide +kernel
private theorem hTR_v12_1 : triRankChunk 87 35 35 13 40 0 409293 = 844637 := by decide +kernel
private theorem hTR_v12 : triRankFastB 87 119 35 35 13 = 844637 := by
  apply triRankFastB_of_chunk
  rw [show 119 + 1 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_v12_0]
  exact hTR_v12_1
private theorem hPK_v12_0 : pluckerChunk 119 35 35 13 154 10 17 cML_v12 rIL_v12 322 40 149 0 0 = (512347, 7486417) := by decide +kernel
private theorem hPK_v12_1 : pluckerChunk 119 35 35 13 154 10 17 cML_v12 rIL_v12 322 40 109 512347 7486417 = (1330726, 37846429) := by decide +kernel
private theorem hPK_v12_2 : pluckerChunk 119 35 35 13 154 10 17 cML_v12 rIL_v12 322 40 69 1330726 37846429 = (1634961, 60346694) := by decide +kernel
private theorem hPK_v12_3 : pluckerChunk 119 35 35 13 154 10 17 cML_v12 rIL_v12 322 40 29 1634961 60346694 = (1641067, 60988619) := by decide +kernel
private theorem hPK_v12_4 : pluckerChunk 119 35 35 13 154 10 17 cML_v12 rIL_v12 322 29 0 1641067 60988619 = (1641067, 60988619) := by decide +kernel
private theorem hPK_v12 : pluckerUGFast 119 35 35 13 154 10 = (1641067, 60988619) := by
  apply pluckerUGFast_of_chunk hMF_v12 hsB_v12 hML_v12 hRL_v12
  rw [show 35 + 154 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_v12_0]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_v12_1]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_v12_2]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_v12_3]
  exact hPK_v12_4

theorem checked12_2601 : proved 2601 2900 device12 := by
  change skewCheck 2601 2900 8500000 13 ⟨87, 119, 35, 35, 13, 10, 152⟩ = true
  exact skewCheck_of_vals hTS_v12 hTR_v12 hPK_z12 hPK_v12 (by decide +kernel)

def device21 : Device := ⟨⟨72, 98, 30, 30, 12, 15, 95⟩, 459, 1⟩

private def cML_z21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 181, 192, 202, 211, 219, 226, 232, 237, 241, 244, 246]
private def rIL_z21 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237]
private theorem hMF_z21 : cFastB 30 30 12 128 30 30 = 247 := by decide +kernel
private theorem hsB_z21 : Nat.sqrt 247 = 15 := by decide +kernel
private theorem hML_z21 : buildCMid 30 30 12 128 (nmin (98 + 1) 30) 0 = cML_z21 := by decide +kernel
private theorem hRL_z21 : buildRInf 1 247 200 1 = rIL_z21 := by decide +kernel
private theorem hPK_z21_0 : pluckerChunk 98 30 30 12 128 1 15 cML_z21 rIL_z21 247 40 118 0 0 = (406079, 2367666) := by decide +kernel
private theorem hPK_z21_1 : pluckerChunk 98 30 30 12 128 1 15 cML_z21 rIL_z21 247 40 78 406079 2367666 = (950433, 16829983) := by decide +kernel
private theorem hPK_z21_2 : pluckerChunk 98 30 30 12 128 1 15 cML_z21 rIL_z21 247 40 38 950433 16829983 = (1110488, 26606655) := by decide +kernel
private theorem hPK_z21_3 : pluckerChunk 98 30 30 12 128 1 15 cML_z21 rIL_z21 247 38 0 1110488 26606655 = (1110934, 26647515) := by decide +kernel
private theorem hPK_z21 : pluckerUGFast 98 30 30 12 128 1 = (1110934, 26647515) := by
  apply pluckerUGFast_of_chunk hMF_z21 hsB_z21 hML_z21 hRL_z21
  rw [show 30 + 128 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_z21_0]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_z21_1]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_z21_2]
  exact hPK_z21_3
private def cML_v21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 181, 192, 202, 211, 219, 226, 232, 237, 241, 244, 246]
private def rIL_v21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240]
private theorem hMF_v21 : cFastB 30 30 12 128 30 30 = 247 := by decide +kernel
private theorem hsB_v21 : Nat.sqrt 247 = 15 := by decide +kernel
private theorem hML_v21 : buildCMid 30 30 12 128 (nmin (98 + 1) 30) 0 = cML_v21 := by decide +kernel
private theorem hRL_v21 : buildRInf 15 247 200 1 = rIL_v21 := by decide +kernel
private theorem hTS_v21 : triStatsFast 98 30 30 12 = (20748, 1166828, 394264) := by decide +kernel
private theorem hTR_v21_0 : triRankChunk 72 30 30 12 80 19 0 = 365290 := by decide +kernel
private theorem hTR_v21_1 : triRankChunk 72 30 30 12 19 0 365290 = 440001 := by decide +kernel
private theorem hTR_v21 : triRankFastB 72 98 30 30 12 = 440001 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_v21_0]
  exact hTR_v21_1
private theorem hPK_v21_0 : pluckerChunk 98 30 30 12 128 15 15 cML_v21 rIL_v21 247 40 118 0 0 = (329629, 6859678) := by decide +kernel
private theorem hPK_v21_1 : pluckerChunk 98 30 30 12 128 15 15 cML_v21 rIL_v21 247 40 78 329629 6859678 = (676449, 22625858) := by decide +kernel
private theorem hPK_v21_2 : pluckerChunk 98 30 30 12 128 15 15 cML_v21 rIL_v21 247 40 38 676449 22625858 = (706886, 24942373) := by decide +kernel
private theorem hPK_v21_3 : pluckerChunk 98 30 30 12 128 15 15 cML_v21 rIL_v21 247 38 0 706886 24942373 = (706886, 24942373) := by decide +kernel
private theorem hPK_v21 : pluckerUGFast 98 30 30 12 128 15 = (706886, 24942373) := by
  apply pluckerUGFast_of_chunk hMF_v21 hsB_v21 hML_v21 hRL_v21
  rw [show 30 + 128 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_v21_0]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_v21_1]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_v21_2]
  exact hPK_v21_3

theorem checked21_2601 : proved 2601 2900 device21 := by
  change skewCheck 2601 2900 459 1 ⟨72, 98, 30, 30, 12, 15, 95⟩ = true
  exact skewCheck_of_vals hTS_v21 hTR_v21 hPK_z21 hPK_v21 (by decide +kernel)

def device30 : Device := ⟨⟨54, 74, 21, 21, 8, 1, 160⟩, 8500000, 8⟩

private def cML_z30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_z30 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117]
private theorem hMF_z30 : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem hsB_z30 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem hML_z30 : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_z30 := by decide +kernel
private theorem hRL_z30 : buildRInf 8 126 200 1 = rIL_z30 := by decide +kernel
private theorem hPK_z30_0 : pluckerChunk 74 21 21 8 95 8 11 cML_z30 rIL_z30 126 40 76 0 0 = (159612, 2649598) := by decide +kernel
private theorem hPK_z30_1 : pluckerChunk 74 21 21 8 95 8 11 cML_z30 rIL_z30 126 40 36 159612 2649598 = (236418, 5864761) := by decide +kernel
private theorem hPK_z30_2 : pluckerChunk 74 21 21 8 95 8 11 cML_z30 rIL_z30 126 36 0 236418 5864761 = (236418, 5864761) := by decide +kernel
private theorem hPK_z30 : pluckerUGFast 74 21 21 8 95 8 = (236418, 5864761) := by
  apply pluckerUGFast_of_chunk hMF_z30 hsB_z30 hML_z30 hRL_z30
  rw [show 21 + 95 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_z30_0]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_z30_1]
  exact hPK_z30_2
private def cML_v30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_v30 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118]
private theorem hMF_v30 : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem hsB_v30 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem hML_v30 : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_v30 := by decide +kernel
private theorem hRL_v30 : buildRInf 1 126 200 1 = rIL_v30 := by decide +kernel
private theorem hTS_v30 : triStatsFast 74 21 21 8 = (8127, 341922, 107214) := by decide +kernel
private theorem hTR_v30_0 : triRankChunk 54 21 21 8 75 0 0 = 130311 := by decide +kernel
private theorem hTR_v30 : triRankFastB 54 74 21 21 8 = 130311 := by
  apply triRankFastB_of_chunk
  exact hTR_v30_0
private theorem hPK_v30_0 : pluckerChunk 74 21 21 8 95 1 11 cML_v30 rIL_v30 126 40 76 0 0 = (189214, 1536344) := by decide +kernel
private theorem hPK_v30_1 : pluckerChunk 74 21 21 8 95 1 11 cML_v30 rIL_v30 126 40 36 189214 1536344 = (317689, 5874853) := by decide +kernel
private theorem hPK_v30_2 : pluckerChunk 74 21 21 8 95 1 11 cML_v30 rIL_v30 126 36 0 317689 5874853 = (321039, 6083835) := by decide +kernel
private theorem hPK_v30 : pluckerUGFast 74 21 21 8 95 1 = (321039, 6083835) := by
  apply pluckerUGFast_of_chunk hMF_v30 hsB_v30 hML_v30 hRL_v30
  rw [show 21 + 95 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_v30_0]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_v30_1]
  exact hPK_v30_2

theorem checked30_2341 : proved 2341 2600 device30 := by
  change skewCheck 2341 2600 8500000 8 ⟨54, 74, 21, 21, 8, 1, 160⟩ = true
  exact skewCheck_of_vals hTS_v30 hTR_v30 hPK_z30 hPK_v30 (by decide +kernel)

def device39 : Device := ⟨⟨45, 62, 17, 17, 5, 1, 117⟩, 8500000, 5⟩

private def cML_z39 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 68, 72, 75, 77]
private def rIL_z39 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem hMF_z39 : cFastB 17 17 5 79 17 17 = 78 := by decide +kernel
private theorem hsB_z39 : Nat.sqrt 78 = 8 := by decide +kernel
private theorem hML_z39 : buildCMid 17 17 5 79 (nmin (62 + 1) 17) 0 = cML_z39 := by decide +kernel
private theorem hRL_z39 : buildRInf 5 78 200 1 = rIL_z39 := by decide +kernel
private theorem hPK_z39_0 : pluckerChunk 62 17 17 5 79 5 8 cML_z39 rIL_z39 78 40 56 0 0 = (88861, 1321258) := by decide +kernel
private theorem hPK_z39_1 : pluckerChunk 62 17 17 5 79 5 8 cML_z39 rIL_z39 78 40 16 88861 1321258 = (111721, 2213637) := by decide +kernel
private theorem hPK_z39_2 : pluckerChunk 62 17 17 5 79 5 8 cML_z39 rIL_z39 78 16 0 111721 2213637 = (111721, 2213637) := by decide +kernel
private theorem hPK_z39 : pluckerUGFast 62 17 17 5 79 5 = (111721, 2213637) := by
  apply pluckerUGFast_of_chunk hMF_z39 hsB_z39 hML_z39 hRL_z39
  rw [show 17 + 79 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_z39_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_z39_1]
  exact hPK_z39_2
private def cML_v39 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 68, 72, 75, 77]
private def rIL_v39 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_v39 : cFastB 17 17 5 79 17 17 = 78 := by decide +kernel
private theorem hsB_v39 : Nat.sqrt 78 = 8 := by decide +kernel
private theorem hML_v39 : buildCMid 17 17 5 79 (nmin (62 + 1) 17) 0 = cML_v39 := by decide +kernel
private theorem hRL_v39 : buildRInf 1 78 200 1 = rIL_v39 := by decide +kernel
private theorem hTS_v39 : triStatsFast 62 17 17 5 = (4251, 149188, 43534) := by decide +kernel
private theorem hTR_v39_0 : triRankChunk 45 17 17 5 63 0 0 = 57030 := by decide +kernel
private theorem hTR_v39 : triRankFastB 45 62 17 17 5 = 57030 := by
  apply triRankFastB_of_chunk
  exact hTR_v39_0
private theorem hPK_v39_0 : pluckerChunk 62 17 17 5 79 1 8 cML_v39 rIL_v39 78 40 56 0 0 = (101414, 997987) := by decide +kernel
private theorem hPK_v39_1 : pluckerChunk 62 17 17 5 79 1 8 cML_v39 rIL_v39 78 40 16 101414 997987 = (137989, 2264310) := by decide +kernel
private theorem hPK_v39_2 : pluckerChunk 62 17 17 5 79 1 8 cML_v39 rIL_v39 78 16 0 137989 2264310 = (137989, 2264310) := by decide +kernel
private theorem hPK_v39 : pluckerUGFast 62 17 17 5 79 1 = (137989, 2264310) := by
  apply pluckerUGFast_of_chunk hMF_v39 hsB_v39 hML_v39 hRL_v39
  rw [show 17 + 79 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_v39_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_v39_1]
  exact hPK_v39_2

theorem checked39_3201 : proved 3201 3429 device39 := by
  change skewCheck 3201 3429 8500000 5 ⟨45, 62, 17, 17, 5, 1, 117⟩ = true
  exact skewCheck_of_vals hTS_v39 hTR_v39 hPK_z39 hPK_v39 (by decide +kernel)

def device48 : Device := ⟨⟨36, 49, 14, 14, 5, 0, 130⟩, 229, 0⟩

private def cML_z48 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_z48 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem hMF_z48 : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem hsB_z48 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem hML_z48 : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_z48 := by decide +kernel
private theorem hRL_z48 : buildRInf 0 60 200 1 = rIL_z48 := by decide +kernel
private theorem hPK_z48_0 : pluckerChunk 49 14 14 5 63 0 7 cML_z48 rIL_z48 60 40 37 0 0 = (61270, 538967) := by decide +kernel
private theorem hPK_z48_1 : pluckerChunk 49 14 14 5 63 0 7 cML_z48 rIL_z48 60 37 0 61270 538967 = (71782, 865907) := by decide +kernel
private theorem hPK_z48 : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk hMF_z48 hsB_z48 hML_z48 hRL_z48
  rw [show 14 + 63 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_z48_0]
  exact hPK_z48_1
private def cML_v48 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_v48 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem hMF_v48 : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem hsB_v48 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem hML_v48 : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_v48 := by decide +kernel
private theorem hRL_v48 : buildRInf 0 60 200 1 = rIL_v48 := by decide +kernel
private theorem hTS_v48 : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := by decide +kernel
private theorem hTR_v48_0 : triRankChunk 36 14 14 5 50 0 0 = 28020 := by decide +kernel
private theorem hTR_v48 : triRankFastB 36 49 14 14 5 = 28020 := by
  apply triRankFastB_of_chunk
  exact hTR_v48_0
private theorem hPK_v48_0 : pluckerChunk 49 14 14 5 63 0 7 cML_v48 rIL_v48 60 40 37 0 0 = (61270, 538967) := by decide +kernel
private theorem hPK_v48_1 : pluckerChunk 49 14 14 5 63 0 7 cML_v48 rIL_v48 60 37 0 61270 538967 = (71782, 865907) := by decide +kernel
private theorem hPK_v48 : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk hMF_v48 hsB_v48 hML_v48 hRL_v48
  rw [show 14 + 63 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_v48_0]
  exact hPK_v48_1

theorem checked48_2341 : proved 2341 2600 device48 := by
  change skewCheck 2341 2600 229 0 ⟨36, 49, 14, 14, 5, 0, 130⟩ = true
  exact skewCheck_of_vals hTS_v48 hTR_v48 hPK_z48 hPK_v48 (by decide +kernel)

def device57 : Device := ⟨⟨25, 34, 9, 9, 4, 0, 272⟩, 229, 0⟩

private def cML_z57 : List ℕ := [1, 3, 6, 10, 15, 20, 24, 27, 29]
private def rIL_z57 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25]
private theorem hMF_z57 : cFastB 9 9 4 43 9 9 = 30 := by decide +kernel
private theorem hsB_z57 : Nat.sqrt 30 = 5 := by decide +kernel
private theorem hML_z57 : buildCMid 9 9 4 43 (nmin (34 + 1) 9) 0 = cML_z57 := by decide +kernel
private theorem hRL_z57 : buildRInf 0 30 200 1 = rIL_z57 := by decide +kernel
private theorem hPK_z57_0 : pluckerChunk 34 9 9 4 43 0 5 cML_z57 rIL_z57 30 40 12 0 0 = (17491, 151575) := by decide +kernel
private theorem hPK_z57_1 : pluckerChunk 34 9 9 4 43 0 5 cML_z57 rIL_z57 30 12 0 17491 151575 = (17540, 153100) := by decide +kernel
private theorem hPK_z57 : pluckerUGFast 34 9 9 4 43 0 = (17540, 153100) := by
  apply pluckerUGFast_of_chunk hMF_z57 hsB_z57 hML_z57 hRL_z57
  rw [show 9 + 43 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_z57_0]
  exact hPK_z57_1
private def cML_v57 : List ℕ := [1, 3, 6, 10, 15, 20, 24, 27, 29]
private def rIL_v57 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25]
private theorem hMF_v57 : cFastB 9 9 4 43 9 9 = 30 := by decide +kernel
private theorem hsB_v57 : Nat.sqrt 30 = 5 := by decide +kernel
private theorem hML_v57 : buildCMid 9 9 4 43 (nmin (34 + 1) 9) 0 = cML_v57 := by decide +kernel
private theorem hRL_v57 : buildRInf 0 30 200 1 = rIL_v57 := by decide +kernel
private theorem hTS_v57 : triStatsFast 34 9 9 4 = (915, 17540, 5190) := by decide +kernel
private theorem hTR_v57_0 : triRankChunk 25 9 9 4 35 0 0 = 7050 := by decide +kernel
private theorem hTR_v57 : triRankFastB 25 34 9 9 4 = 7050 := by
  apply triRankFastB_of_chunk
  exact hTR_v57_0
private theorem hPK_v57_0 : pluckerChunk 34 9 9 4 43 0 5 cML_v57 rIL_v57 30 40 12 0 0 = (17491, 151575) := by decide +kernel
private theorem hPK_v57_1 : pluckerChunk 34 9 9 4 43 0 5 cML_v57 rIL_v57 30 12 0 17491 151575 = (17540, 153100) := by decide +kernel
private theorem hPK_v57 : pluckerUGFast 34 9 9 4 43 0 = (17540, 153100) := by
  apply pluckerUGFast_of_chunk hMF_v57 hsB_v57 hML_v57 hRL_v57
  rw [show 9 + 43 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_v57_0]
  exact hPK_v57_1

theorem checked57_3201 : proved 3201 3429 device57 := by
  change skewCheck 3201 3429 229 0 ⟨25, 34, 9, 9, 4, 0, 272⟩ = true
  exact skewCheck_of_vals hTS_v57 hTR_v57 hPK_z57 hPK_v57 (by decide +kernel)


end Koala7039.Projection
