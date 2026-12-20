import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet5 : Device := ⟨⟨161, 221, 62, 58, 22, 58, 739⟩, 20000000, 22⟩

private def cML_z5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 552, 575, 598, 621, 644, 667, 690, 712, 733, 753, 772, 790, 807, 823, 838, 852, 865, 877, 888, 898, 907, 915, 922, 928]
private def rIL_z5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841, 881, 922]
private theorem hMF_z5 : cFastB 62 58 22 283 58 62 = 933 := by decide +kernel
private theorem hsB_z5 : Nat.sqrt 933 = 30 := by decide +kernel
private theorem hML_z5 : buildCMid 62 58 22 283 (nmin (221 + 1) 58) 0 = cML_z5 := by decide +kernel
private theorem hRL_z5 : buildRInf 22 933 200 1 = rIL_z5 := by decide +kernel
private theorem hPK_z5_0 : pluckerChunk 221 62 58 22 283 22 30 cML_z5 rIL_z5 933 40 305 0 0 = (1079701, 28082367) := by decide +kernel
private theorem hPK_z5_1 : pluckerChunk 221 62 58 22 283 22 30 cML_z5 rIL_z5 933 40 265 1079701 28082367 = (6125833, 201605224) := by decide +kernel
private theorem hPK_z5_2 : pluckerChunk 221 62 58 22 283 22 30 cML_z5 rIL_z5 933 40 225 6125833 201605224 = (10714973, 512120024) := by decide +kernel
private theorem hPK_z5_3 : pluckerChunk 221 62 58 22 283 22 30 cML_z5 rIL_z5 933 40 185 10714973 512120024 = (13811313, 844465224) := by decide +kernel
private theorem hPK_z5_4 : pluckerChunk 221 62 58 22 283 22 30 cML_z5 rIL_z5 933 40 145 13811313 844465224 = (15414853, 1079216743) := by decide +kernel
private theorem hPK_z5_5 : pluckerChunk 221 62 58 22 283 22 30 cML_z5 rIL_z5 933 40 105 15414853 1079216743 = (15697010, 1130397904) := by decide +kernel
private theorem hPK_z5_6 : pluckerChunk 221 62 58 22 283 22 30 cML_z5 rIL_z5 933 40 65 15697010 1130397904 = (15697010, 1130397904) := by decide +kernel
private theorem hPK_z5_7 : pluckerChunk 221 62 58 22 283 22 30 cML_z5 rIL_z5 933 40 25 15697010 1130397904 = (15697010, 1130397904) := by decide +kernel
private theorem hPK_z5_8 : pluckerChunk 221 62 58 22 283 22 30 cML_z5 rIL_z5 933 25 0 15697010 1130397904 = (15697010, 1130397904) := by decide +kernel
private theorem hPK_z5 : pluckerUGFast 221 62 58 22 283 22 = (15697010, 1130397904) := by
  apply pluckerUGFast_of_chunk hMF_z5 hsB_z5 hML_z5 hRL_z5
  rw [show 62 + 283 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_0]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_1]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_2]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_3]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_4]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_5]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_6]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_7]
  exact hPK_z5_8
private def cML_v5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 552, 575, 598, 621, 644, 667, 690, 712, 733, 753, 772, 790, 807, 823, 838, 852, 865, 877, 888, 898, 907, 915, 922, 928]
private def rIL_v5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem hMF_v5 : cFastB 62 58 22 283 58 62 = 933 := by decide +kernel
private theorem hsB_v5 : Nat.sqrt 933 = 30 := by decide +kernel
private theorem hML_v5 : buildCMid 62 58 22 283 (nmin (221 + 1) 58) 0 = cML_v5 := by decide +kernel
private theorem hRL_v5 : buildRInf 58 933 200 1 = rIL_v5 := by decide +kernel
private theorem hTS_v5 : triStatsFast 221 62 58 22 = (178493, 22379877, 6905835) := by decide +kernel
private theorem hTR_v5_0 : triRankChunk 161 62 58 22 80 142 0 = 522798 := by decide +kernel
private theorem hTR_v5_1 : triRankChunk 161 62 58 22 80 62 522798 = 5014947 := by decide +kernel
private theorem hTR_v5_2 : triRankChunk 161 62 58 22 62 0 5014947 = 8461483 := by decide +kernel
private theorem hTR_v5 : triRankFastB 161 221 62 58 22 = 8461483 := by
  apply triRankFastB_of_chunk
  rw [show 221 + 1 = 80 + 142 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_0]
  rw [show 142 = 80 + 62 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_1]
  exact hTR_v5_2
private theorem hPK_v5_0 : pluckerChunk 221 62 58 22 283 58 30 cML_v5 rIL_v5 933 40 305 0 0 = (865501, 53676999) := by decide +kernel
private theorem hPK_v5_1 : pluckerChunk 221 62 58 22 283 58 30 cML_v5 rIL_v5 933 40 265 865501 53676999 = (4763093, 328712400) := by decide +kernel
private theorem hPK_v5_2 : pluckerChunk 221 62 58 22 283 58 30 cML_v5 rIL_v5 933 40 225 4763093 328712400 = (7991633, 664097840) := by decide +kernel
private theorem hPK_v5_3 : pluckerChunk 221 62 58 22 283 58 30 cML_v5 rIL_v5 933 40 185 7991633 664097840 = (9727373, 912465680) := by decide +kernel
private theorem hPK_v5_4 : pluckerChunk 221 62 58 22 283 58 30 cML_v5 rIL_v5 933 40 145 9727373 912465680 = (10087409, 976763797) := by decide +kernel
private theorem hPK_v5_5 : pluckerChunk 221 62 58 22 283 58 30 cML_v5 rIL_v5 933 40 105 10087409 976763797 = (10087409, 976763797) := by decide +kernel
private theorem hPK_v5_6 : pluckerChunk 221 62 58 22 283 58 30 cML_v5 rIL_v5 933 40 65 10087409 976763797 = (10087409, 976763797) := by decide +kernel
private theorem hPK_v5_7 : pluckerChunk 221 62 58 22 283 58 30 cML_v5 rIL_v5 933 40 25 10087409 976763797 = (10087409, 976763797) := by decide +kernel
private theorem hPK_v5_8 : pluckerChunk 221 62 58 22 283 58 30 cML_v5 rIL_v5 933 25 0 10087409 976763797 = (10087409, 976763797) := by decide +kernel
private theorem hPK_v5 : pluckerUGFast 221 62 58 22 283 58 = (10087409, 976763797) := by
  apply pluckerUGFast_of_chunk hMF_v5 hsB_v5 hML_v5 hRL_v5
  rw [show 62 + 283 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_0]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_1]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_2]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_3]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_4]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_5]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_6]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_7]
  exact hPK_v5_8

theorem entry5_2901 : proved 2901 3322 sheet5 := by
  change skewCheck 2901 3322 20000000 22 ⟨161, 221, 62, 58, 22, 58, 739⟩ = true
  exact skewCheck_of_vals hTS_v5 hTR_v5 hPK_z5 hPK_v5 (by decide +kernel)

def sheet21 : Device := ⟨⟨123, 168, 51, 51, 23, 51, 210⟩, 399, 3⟩

private def cML_z21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_z21 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684]
private theorem hMF_z21 : cFastB 51 51 23 219 51 51 = 696 := by decide +kernel
private theorem hsB_z21 : Nat.sqrt 696 = 26 := by decide +kernel
private theorem hML_z21 : buildCMid 51 51 23 219 (nmin (168 + 1) 51) 0 = cML_z21 := by decide +kernel
private theorem hRL_z21 : buildRInf 3 696 200 1 = rIL_z21 := by decide +kernel
private theorem hPK_z21_0 : pluckerChunk 168 51 51 23 219 3 26 cML_z21 rIL_z21 696 40 230 0 0 = (877401, 6157422) := by decide +kernel
private theorem hPK_z21_1 : pluckerChunk 168 51 51 23 219 3 26 cML_z21 rIL_z21 696 40 190 877401 6157422 = (4243510, 59356244) := by decide +kernel
private theorem hPK_z21_2 : pluckerChunk 168 51 51 23 219 3 26 cML_z21 rIL_z21 696 40 150 4243510 59356244 = (6870628, 184491400) := by decide +kernel
private theorem hPK_z21_3 : pluckerChunk 168 51 51 23 219 3 26 cML_z21 rIL_z21 696 40 110 6870628 184491400 = (8385388, 315434840) := by decide +kernel
private theorem hPK_z21_4 : pluckerChunk 168 51 51 23 219 3 26 cML_z21 rIL_z21 696 40 70 8385388 315434840 = (8839417, 370810764) := by decide +kernel
private theorem hPK_z21_5 : pluckerChunk 168 51 51 23 219 3 26 cML_z21 rIL_z21 696 40 30 8839417 370810764 = (8845729, 371782343) := by decide +kernel
private theorem hPK_z21_6 : pluckerChunk 168 51 51 23 219 3 26 cML_z21 rIL_z21 696 30 0 8845729 371782343 = (8845729, 371782343) := by decide +kernel
private theorem hPK_z21 : pluckerUGFast 168 51 51 23 219 3 = (8845729, 371782343) := by
  apply pluckerUGFast_of_chunk hMF_z21 hsB_z21 hML_z21 hRL_z21
  rw [show 51 + 219 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_z21_0]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_z21_1]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_z21_2]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_z21_3]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_z21_4]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_z21_5]
  exact hPK_z21_6
private def cML_v21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_v21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675]
private theorem hMF_v21 : cFastB 51 51 23 219 51 51 = 696 := by decide +kernel
private theorem hsB_v21 : Nat.sqrt 696 = 26 := by decide +kernel
private theorem hML_v21 : buildCMid 51 51 23 219 (nmin (168 + 1) 51) 0 = cML_v21 := by decide +kernel
private theorem hRL_v21 : buildRInf 51 696 200 1 = rIL_v21 := by decide +kernel
private theorem hTS_v21 : triStatsFast 168 51 51 23 = (99876, 9621968, 3283292) := by decide +kernel
private theorem hTR_v21_0 : triRankChunk 123 51 51 23 80 89 0 = 615725 := by decide +kernel
private theorem hTR_v21_1 : triRankChunk 123 51 51 23 80 9 615725 = 3567036 := by decide +kernel
private theorem hTR_v21_2 : triRankChunk 123 51 51 23 9 0 3567036 = 3586341 := by decide +kernel
private theorem hTR_v21 : triRankFastB 123 168 51 51 23 = 3586341 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_v21_0]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_v21_1]
  exact hTR_v21_2
private theorem hPK_v21_0 : pluckerChunk 168 51 51 23 219 51 26 cML_v21 rIL_v21 696 40 230 0 0 = (591801, 32572398) := by decide +kernel
private theorem hPK_v21_1 : pluckerChunk 168 51 51 23 219 51 26 cML_v21 rIL_v21 696 40 190 591801 32572398 = (2586796, 166842515) := by decide +kernel
private theorem hPK_v21_2 : pluckerChunk 168 51 51 23 219 51 26 cML_v21 rIL_v21 696 40 150 2586796 166842515 = (3625401, 274344123) := by decide +kernel
private theorem hPK_v21_3 : pluckerChunk 168 51 51 23 219 51 26 cML_v21 rIL_v21 696 40 110 3625401 274344123 = (3747544, 291022133) := by decide +kernel
private theorem hPK_v21_4 : pluckerChunk 168 51 51 23 219 51 26 cML_v21 rIL_v21 696 40 70 3747544 291022133 = (3747544, 291022133) := by decide +kernel
private theorem hPK_v21_5 : pluckerChunk 168 51 51 23 219 51 26 cML_v21 rIL_v21 696 40 30 3747544 291022133 = (3747544, 291022133) := by decide +kernel
private theorem hPK_v21_6 : pluckerChunk 168 51 51 23 219 51 26 cML_v21 rIL_v21 696 30 0 3747544 291022133 = (3747544, 291022133) := by decide +kernel
private theorem hPK_v21 : pluckerUGFast 168 51 51 23 219 51 = (3747544, 291022133) := by
  apply pluckerUGFast_of_chunk hMF_v21 hsB_v21 hML_v21 hRL_v21
  rw [show 51 + 219 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_v21_0]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_v21_1]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_v21_2]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_v21_3]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_v21_4]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_v21_5]
  exact hPK_v21_6

theorem entry21_2601 : proved 2601 2900 sheet21 := by
  change skewCheck 2601 2900 399 3 ⟨123, 168, 51, 51, 23, 51, 210⟩ = true
  exact skewCheck_of_vals hTS_v21 hTR_v21 hPK_z21 hPK_v21 (by decide +kernel)

def sheet37 : Device := ⟨⟨90, 123, 38, 38, 16, 10, 124⟩, 25000, 12⟩

private def cML_z37 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 271, 286, 300, 313, 325, 336, 346, 355, 363, 370, 376, 381, 385, 388, 390]
private def rIL_z37 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366]
private theorem hMF_z37 : cFastB 38 38 16 161 38 38 = 391 := by decide +kernel
private theorem hsB_z37 : Nat.sqrt 391 = 19 := by decide +kernel
private theorem hML_z37 : buildCMid 38 38 16 161 (nmin (123 + 1) 38) 0 = cML_z37 := by decide +kernel
private theorem hRL_z37 : buildRInf 12 391 200 1 = rIL_z37 := by decide +kernel
private theorem hPK_z37_0 : pluckerChunk 123 38 38 16 161 12 19 cML_z37 rIL_z37 391 40 159 0 0 = (551202, 8892583) := by decide +kernel
private theorem hPK_z37_1 : pluckerChunk 123 38 38 16 161 12 19 cML_z37 rIL_z37 391 40 119 551202 8892583 = (1595943, 46985038) := by decide +kernel
private theorem hPK_z37_2 : pluckerChunk 123 38 38 16 161 12 19 cML_z37 rIL_z37 391 40 79 1595943 46985038 = (2015893, 77985535) := by decide +kernel
private theorem hPK_z37_3 : pluckerChunk 123 38 38 16 161 12 19 cML_z37 rIL_z37 391 40 39 2015893 77985535 = (2031544, 79628711) := by decide +kernel
private theorem hPK_z37_4 : pluckerChunk 123 38 38 16 161 12 19 cML_z37 rIL_z37 391 39 0 2031544 79628711 = (2031544, 79628711) := by decide +kernel
private theorem hPK_z37 : pluckerUGFast 123 38 38 16 161 12 = (2031544, 79628711) := by
  apply pluckerUGFast_of_chunk hMF_z37 hsB_z37 hML_z37 hRL_z37
  rw [show 38 + 161 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_z37_0]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_z37_1]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_z37_2]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_z37_3]
  exact hPK_z37_4
private def cML_v37 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 271, 286, 300, 313, 325, 336, 346, 355, 363, 370, 376, 381, 385, 388, 390]
private def rIL_v37 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387]
private theorem hMF_v37 : cFastB 38 38 16 161 38 38 = 391 := by decide +kernel
private theorem hsB_v37 : Nat.sqrt 391 = 19 := by decide +kernel
private theorem hML_v37 : buildCMid 38 38 16 161 (nmin (123 + 1) 38) 0 = cML_v37 := by decide +kernel
private theorem hRL_v37 : buildRInf 10 391 200 1 = rIL_v37 := by decide +kernel
private theorem hTS_v37 : triStatsFast 123 38 38 16 = (41055, 2901611, 996217) := by decide +kernel
private theorem hTR_v37_0 : triRankChunk 90 38 38 16 80 44 0 = 487658 := by decide +kernel
private theorem hTR_v37_1 : triRankChunk 90 38 38 16 44 0 487658 = 1077677 := by decide +kernel
private theorem hTR_v37 : triRankFastB 90 123 38 38 16 = 1077677 := by
  apply triRankFastB_of_chunk
  rw [show 123 + 1 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_v37_0]
  exact hTR_v37_1
private theorem hPK_v37_0 : pluckerChunk 123 38 38 16 161 10 19 cML_v37 rIL_v37 391 40 159 0 0 = (563025, 7954264) := by decide +kernel
private theorem hPK_v37_1 : pluckerChunk 123 38 38 16 161 10 19 cML_v37 rIL_v37 391 40 119 563025 7954264 = (1646288, 44841493) := by decide +kernel
private theorem hPK_v37_2 : pluckerChunk 123 38 38 16 161 10 19 cML_v37 rIL_v37 391 40 79 1646288 44841493 = (2105258, 77698366) := by decide +kernel
private theorem hPK_v37_3 : pluckerChunk 123 38 38 16 161 10 19 cML_v37 rIL_v37 391 40 39 2105258 77698366 = (2130073, 80244299) := by decide +kernel
private theorem hPK_v37_4 : pluckerChunk 123 38 38 16 161 10 19 cML_v37 rIL_v37 391 39 0 2130073 80244299 = (2130073, 80244299) := by decide +kernel
private theorem hPK_v37 : pluckerUGFast 123 38 38 16 161 10 = (2130073, 80244299) := by
  apply pluckerUGFast_of_chunk hMF_v37 hsB_v37 hML_v37 hRL_v37
  rw [show 38 + 161 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_v37_0]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_v37_1]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_v37_2]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_v37_3]
  exact hPK_v37_4

theorem entry37_2031 : proved 2031 2600 sheet37 := by
  change skewCheck 2031 2600 25000 12 ⟨90, 123, 38, 38, 16, 10, 124⟩ = true
  exact skewCheck_of_vals hTS_v37 hTR_v37 hPK_z37 hPK_v37 (by decide +kernel)

def sheet53 : Device := ⟨⟨77, 106, 28, 28, 11, 19, 485⟩, 8500000, 9⟩

private def cML_z53 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_z53 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207]
private theorem hMF_z53 : cFastB 28 28 11 134 28 28 = 216 := by decide +kernel
private theorem hsB_z53 : Nat.sqrt 216 = 14 := by decide +kernel
private theorem hML_z53 : buildCMid 28 28 11 134 (nmin (106 + 1) 28) 0 = cML_z53 := by decide +kernel
private theorem hRL_z53 : buildRInf 9 216 200 1 = rIL_z53 := by decide +kernel
private theorem hPK_z53_0 : pluckerChunk 106 28 28 11 134 9 14 cML_z53 rIL_z53 216 40 122 0 0 = (373680, 5722683) := by decide +kernel
private theorem hPK_z53_1 : pluckerChunk 106 28 28 11 134 9 14 cML_z53 rIL_z53 216 40 82 373680 5722683 = (794640, 23292723) := by decide +kernel
private theorem hPK_z53_2 : pluckerChunk 106 28 28 11 134 9 14 cML_z53 rIL_z53 216 40 42 794640 23292723 = (885831, 30125008) := by decide +kernel
private theorem hPK_z53_3 : pluckerChunk 106 28 28 11 134 9 14 cML_z53 rIL_z53 216 40 2 885831 30125008 = (885831, 30125008) := by decide +kernel
private theorem hPK_z53_4 : pluckerChunk 106 28 28 11 134 9 14 cML_z53 rIL_z53 216 2 0 885831 30125008 = (885831, 30125008) := by decide +kernel
private theorem hPK_z53 : pluckerUGFast 106 28 28 11 134 9 = (885831, 30125008) := by
  apply pluckerUGFast_of_chunk hMF_z53 hsB_z53 hML_z53 hRL_z53
  rw [show 28 + 134 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_z53_0]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_z53_1]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_z53_2]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_z53_3]
  exact hPK_z53_4
private def cML_v53 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_v53 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192]
private theorem hMF_v53 : cFastB 28 28 11 134 28 28 = 216 := by decide +kernel
private theorem hsB_v53 : Nat.sqrt 216 = 14 := by decide +kernel
private theorem hML_v53 : buildCMid 28 28 11 134 (nmin (106 + 1) 28) 0 = cML_v53 := by decide +kernel
private theorem hRL_v53 : buildRInf 19 216 200 1 = rIL_v53 := by decide +kernel
private theorem hTS_v53 : triStatsFast 106 28 28 11 = (20088, 1201086, 356730) := by decide +kernel
private theorem hTR_v53_0 : triRankChunk 77 28 28 11 80 27 0 = 295558 := by decide +kernel
private theorem hTR_v53_1 : triRankChunk 77 28 28 11 27 0 295558 = 459858 := by decide +kernel
private theorem hTR_v53 : triRankFastB 77 106 28 28 11 = 459858 := by
  apply triRankFastB_of_chunk
  rw [show 106 + 1 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_v53_0]
  exact hTR_v53_1
private theorem hPK_v53_0 : pluckerChunk 106 28 28 11 134 19 14 cML_v53 rIL_v53 216 40 122 0 0 = (325693, 8288811) := by decide +kernel
private theorem hPK_v53_1 : pluckerChunk 106 28 28 11 134 19 14 cML_v53 rIL_v53 216 40 82 325693 8288811 = (656573, 25335611) := by decide +kernel
private theorem hPK_v53_2 : pluckerChunk 106 28 28 11 134 19 14 cML_v53 rIL_v53 216 40 42 656573 25335611 = (694433, 28457676) := by decide +kernel
private theorem hPK_v53_3 : pluckerChunk 106 28 28 11 134 19 14 cML_v53 rIL_v53 216 40 2 694433 28457676 = (694433, 28457676) := by decide +kernel
private theorem hPK_v53_4 : pluckerChunk 106 28 28 11 134 19 14 cML_v53 rIL_v53 216 2 0 694433 28457676 = (694433, 28457676) := by decide +kernel
private theorem hPK_v53 : pluckerUGFast 106 28 28 11 134 19 = (694433, 28457676) := by
  apply pluckerUGFast_of_chunk hMF_v53 hsB_v53 hML_v53 hRL_v53
  rw [show 28 + 134 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_v53_0]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_v53_1]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_v53_2]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_v53_3]
  exact hPK_v53_4

theorem entry53_3201 : proved 3201 3322 sheet53 := by
  change skewCheck 3201 3322 8500000 9 ⟨77, 106, 28, 28, 11, 19, 485⟩ = true
  exact skewCheck_of_vals hTS_v53 hTR_v53 hPK_z53 hPK_v53 (by decide +kernel)

def sheet69 : Device := ⟨⟨59, 81, 23, 23, 8, 4, 128⟩, 25000, 8⟩

private def cML_z69 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_z69 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132]
private theorem hMF_z69 : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem hsB_z69 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem hML_z69 : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_z69 := by decide +kernel
private theorem hRL_z69 : buildRInf 8 144 200 1 = rIL_z69 := by decide +kernel
private theorem hPK_z69_0 : pluckerChunk 81 23 23 8 104 8 12 cML_z69 rIL_z69 144 40 87 0 0 = (200489, 3212240) := by decide +kernel
private theorem hPK_z69_1 : pluckerChunk 81 23 23 8 104 8 12 cML_z69 rIL_z69 144 40 47 200489 3212240 = (329919, 8710802) := by decide +kernel
private theorem hPK_z69_2 : pluckerChunk 81 23 23 8 104 8 12 cML_z69 rIL_z69 144 40 7 329919 8710802 = (331071, 8794292) := by decide +kernel
private theorem hPK_z69_3 : pluckerChunk 81 23 23 8 104 8 12 cML_z69 rIL_z69 144 7 0 331071 8794292 = (331071, 8794292) := by decide +kernel
private theorem hPK_z69 : pluckerUGFast 81 23 23 8 104 8 = (331071, 8794292) := by
  apply pluckerUGFast_of_chunk hMF_z69 hsB_z69 hML_z69 hRL_z69
  rw [show 23 + 104 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_z69_0]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_z69_1]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_z69_2]
  exact hPK_z69_3
private def cML_v69 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_v69 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139]
private theorem hMF_v69 : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem hsB_v69 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem hML_v69 : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_v69 := by decide +kernel
private theorem hRL_v69 : buildRInf 4 144 200 1 = rIL_v69 := by decide +kernel
private theorem hTS_v69 : triStatsFast 81 23 23 8 = (10152, 467520, 144876) := by decide +kernel
private theorem hTR_v69_0 : triRankChunk 59 23 23 8 80 2 0 = 177067 := by decide +kernel
private theorem hTR_v69_1 : triRankChunk 59 23 23 8 2 0 177067 = 177300 := by decide +kernel
private theorem hTR_v69 : triRankFastB 59 81 23 23 8 = 177300 := by
  apply triRankFastB_of_chunk
  rw [show 81 + 1 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_v69_0]
  exact hTR_v69_1
private theorem hPK_v69_0 : pluckerChunk 81 23 23 8 104 4 12 cML_v69 rIL_v69 144 40 87 0 0 = (217402, 2503771) := by decide +kernel
private theorem hPK_v69_1 : pluckerChunk 81 23 23 8 104 4 12 cML_v69 rIL_v69 144 40 47 217402 2503771 = (377047, 8590785) := by decide +kernel
private theorem hPK_v69_2 : pluckerChunk 81 23 23 8 104 4 12 cML_v69 rIL_v69 144 40 7 377047 8590785 = (382703, 8971920) := by decide +kernel
private theorem hPK_v69_3 : pluckerChunk 81 23 23 8 104 4 12 cML_v69 rIL_v69 144 7 0 382703 8971920 = (382703, 8971920) := by decide +kernel
private theorem hPK_v69 : pluckerUGFast 81 23 23 8 104 4 = (382703, 8971920) := by
  apply pluckerUGFast_of_chunk hMF_v69 hsB_v69 hML_v69 hRL_v69
  rw [show 23 + 104 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_v69_0]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_v69_1]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_v69_2]
  exact hPK_v69_3

theorem entry69_2901 : proved 2901 3322 sheet69 := by
  change skewCheck 2901 3322 25000 8 ⟨59, 81, 23, 23, 8, 4, 128⟩ = true
  exact skewCheck_of_vals hTS_v69 hTR_v69 hPK_z69 hPK_v69 (by decide +kernel)

def sheet85 : Device := ⟨⟨50, 68, 20, 20, 7, 2, 127⟩, 8500000, 7⟩

private def cML_z85 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_z85 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98]
private theorem hMF_z85 : cFastB 20 20 7 88 20 20 = 112 := by decide +kernel
private theorem hsB_z85 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem hML_z85 : buildCMid 20 20 7 88 (nmin (68 + 1) 20) 0 = cML_z85 := by decide +kernel
private theorem hRL_z85 : buildRInf 7 112 200 1 = rIL_z85 := by decide +kernel
private theorem hPK_z85_0 : pluckerChunk 68 20 20 7 88 7 10 cML_z85 rIL_z85 112 40 68 0 0 = (130722, 2075822) := by decide +kernel
private theorem hPK_z85_1 : pluckerChunk 68 20 20 7 88 7 10 cML_z85 rIL_z85 112 40 28 130722 2075822 = (179358, 4024189) := by decide +kernel
private theorem hPK_z85_2 : pluckerChunk 68 20 20 7 88 7 10 cML_z85 rIL_z85 112 28 0 179358 4024189 = (179358, 4024189) := by decide +kernel
private theorem hPK_z85 : pluckerUGFast 68 20 20 7 88 7 = (179358, 4024189) := by
  apply pluckerUGFast_of_chunk hMF_z85 hsB_z85 hML_z85 hRL_z85
  rw [show 20 + 88 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_z85_0]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_z85_1]
  exact hPK_z85_2
private def cML_v85 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_v85 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem hMF_v85 : cFastB 20 20 7 88 20 20 = 112 := by decide +kernel
private theorem hsB_v85 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem hML_v85 : buildCMid 20 20 7 88 (nmin (68 + 1) 20) 0 = cML_v85 := by decide +kernel
private theorem hRL_v85 : buildRInf 2 112 200 1 = rIL_v85 := by decide +kernel
private theorem hTS_v85 : triStatsFast 68 20 20 7 = (6608, 256508, 81844) := by decide +kernel
private theorem hTR_v85_0 : triRankChunk 50 20 20 7 69 0 0 = 98699 := by decide +kernel
private theorem hTR_v85 : triRankFastB 50 68 20 20 7 = 98699 := by
  apply triRankFastB_of_chunk
  exact hTR_v85_0
private theorem hPK_v85_0 : pluckerChunk 68 20 20 7 88 2 10 cML_v85 rIL_v85 112 40 68 0 0 = (149794, 1492457) := by decide +kernel
private theorem hPK_v85_1 : pluckerChunk 68 20 20 7 88 2 10 cML_v85 rIL_v85 112 40 28 149794 1492457 = (225520, 4145778) := by decide +kernel
private theorem hPK_v85_2 : pluckerChunk 68 20 20 7 88 2 10 cML_v85 rIL_v85 112 28 0 225520 4145778 = (225563, 4148580) := by decide +kernel
private theorem hPK_v85 : pluckerUGFast 68 20 20 7 88 2 = (225563, 4148580) := by
  apply pluckerUGFast_of_chunk hMF_v85 hsB_v85 hML_v85 hRL_v85
  rw [show 20 + 88 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_v85_0]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_v85_1]
  exact hPK_v85_2

theorem entry85_2901 : proved 2901 3322 sheet85 := by
  change skewCheck 2901 3322 8500000 7 ⟨50, 68, 20, 20, 7, 2, 127⟩ = true
  exact skewCheck_of_vals hTS_v85 hTR_v85 hPK_z85 hPK_v85 (by decide +kernel)

def sheet101 : Device := ⟨⟨43, 59, 16, 16, 5, 1, 118⟩, 25000, 5⟩

private def cML_z101 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 62, 66, 69, 71]
private def rIL_z101 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65]
private theorem hMF_z101 : cFastB 16 16 5 75 16 16 = 72 := by decide +kernel
private theorem hsB_z101 : Nat.sqrt 72 = 8 := by decide +kernel
private theorem hML_z101 : buildCMid 16 16 5 75 (nmin (59 + 1) 16) 0 = cML_z101 := by decide +kernel
private theorem hRL_z101 : buildRInf 5 72 200 1 = rIL_z101 := by decide +kernel
private theorem hPK_z101_0 : pluckerChunk 59 16 16 5 75 5 8 cML_z101 rIL_z101 72 40 51 0 0 = (76985, 1159959) := by decide +kernel
private theorem hPK_z101_1 : pluckerChunk 59 16 16 5 75 5 8 cML_z101 rIL_z101 72 40 11 76985 1159959 = (92715, 1769430) := by decide +kernel
private theorem hPK_z101_2 : pluckerChunk 59 16 16 5 75 5 8 cML_z101 rIL_z101 72 11 0 92715 1769430 = (92715, 1769430) := by decide +kernel
private theorem hPK_z101 : pluckerUGFast 59 16 16 5 75 5 = (92715, 1769430) := by
  apply pluckerUGFast_of_chunk hMF_z101 hsB_z101 hML_z101 hRL_z101
  rw [show 16 + 75 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z101_0]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z101_1]
  exact hPK_z101_2
private def cML_v101 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 62, 66, 69, 71]
private def rIL_v101 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_v101 : cFastB 16 16 5 75 16 16 = 72 := by decide +kernel
private theorem hsB_v101 : Nat.sqrt 72 = 8 := by decide +kernel
private theorem hML_v101 : buildCMid 16 16 5 75 (nmin (59 + 1) 16) 0 = cML_v101 := by decide +kernel
private theorem hRL_v101 : buildRInf 1 72 200 1 = rIL_v101 := by decide +kernel
private theorem hTS_v101 : triStatsFast 59 16 16 5 = (3744, 124890, 36424) := by decide +kernel
private theorem hTR_v101_0 : triRankChunk 43 16 16 5 60 0 0 = 48345 := by decide +kernel
private theorem hTR_v101 : triRankFastB 43 59 16 16 5 = 48345 := by
  apply triRankFastB_of_chunk
  exact hTR_v101_0
private theorem hPK_v101_0 : pluckerChunk 59 16 16 5 75 1 8 cML_v101 rIL_v101 72 40 51 0 0 = (88762, 896485) := by decide +kernel
private theorem hPK_v101_1 : pluckerChunk 59 16 16 5 75 1 8 cML_v101 rIL_v101 72 40 11 88762 896485 = (115410, 1812953) := by decide +kernel
private theorem hPK_v101_2 : pluckerChunk 59 16 16 5 75 1 8 cML_v101 rIL_v101 72 11 0 115410 1812953 = (115410, 1812953) := by decide +kernel
private theorem hPK_v101 : pluckerUGFast 59 16 16 5 75 1 = (115410, 1812953) := by
  apply pluckerUGFast_of_chunk hMF_v101 hsB_v101 hML_v101 hRL_v101
  rw [show 16 + 75 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v101_0]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v101_1]
  exact hPK_v101_2

theorem entry101_3201 : proved 3201 3322 sheet101 := by
  change skewCheck 3201 3322 25000 5 ⟨43, 59, 16, 16, 5, 1, 118⟩ = true
  exact skewCheck_of_vals hTS_v101 hTR_v101 hPK_z101 hPK_v101 (by decide +kernel)

def sheet117 : Device := ⟨⟨31, 42, 12, 12, 4, 1, 129⟩, 125, 0⟩

private def cML_z117 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_z117 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_z117 : cFastB 12 12 4 54 12 12 = 45 := by decide +kernel
private theorem hsB_z117 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem hML_z117 : buildCMid 12 12 4 54 (nmin (42 + 1) 12) 0 = cML_z117 := by decide +kernel
private theorem hRL_z117 : buildRInf 0 45 200 1 = rIL_z117 := by decide +kernel
private theorem hPK_z117_0 : pluckerChunk 42 12 12 4 54 0 6 cML_z117 rIL_z117 45 40 26 0 0 = (37196, 338886) := by decide +kernel
private theorem hPK_z117_1 : pluckerChunk 42 12 12 4 54 0 6 cML_z117 rIL_z117 45 26 0 37196 338886 = (39660, 414787) := by decide +kernel
private theorem hPK_z117 : pluckerUGFast 42 12 12 4 54 0 = (39660, 414787) := by
  apply pluckerUGFast_of_chunk hMF_z117 hsB_z117 hML_z117 hRL_z117
  rw [show 12 + 54 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_z117_0]
  exact hPK_z117_1
private def cML_v117 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_v117 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39]
private theorem hMF_v117 : cFastB 12 12 4 54 12 12 = 45 := by decide +kernel
private theorem hsB_v117 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem hML_v117 : buildCMid 12 12 4 54 (nmin (42 + 1) 12) 0 = cML_v117 := by decide +kernel
private theorem hRL_v117 : buildRInf 1 45 200 1 = rIL_v117 := by decide +kernel
private theorem hTS_v117 : triStatsFast 42 12 12 4 = (1665, 39765, 12190) := by decide +kernel
private theorem hTR_v117_0 : triRankChunk 31 12 12 4 43 0 0 = 15730 := by decide +kernel
private theorem hTR_v117 : triRankFastB 31 42 12 12 4 = 15730 := by
  apply triRankFastB_of_chunk
  exact hTR_v117_0
private theorem hPK_v117_0 : pluckerChunk 42 12 12 4 54 1 6 cML_v117 rIL_v117 45 40 26 0 0 = (34403, 362713) := by decide +kernel
private theorem hPK_v117_1 : pluckerChunk 42 12 12 4 54 1 6 cML_v117 rIL_v117 45 26 0 34403 362713 = (35918, 411976) := by decide +kernel
private theorem hPK_v117 : pluckerUGFast 42 12 12 4 54 1 = (35918, 411976) := by
  apply pluckerUGFast_of_chunk hMF_v117 hsB_v117 hML_v117 hRL_v117
  rw [show 12 + 54 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_v117_0]
  exact hPK_v117_1

theorem entry117_3201 : proved 3201 3322 sheet117 := by
  change skewCheck 3201 3322 125 0 ⟨31, 42, 12, 12, 4, 1, 129⟩ = true
  exact skewCheck_of_vals hTS_v117 hTR_v117 hPK_z117 hPK_v117 (by decide +kernel)


end Koala7039.Projection.Cases
