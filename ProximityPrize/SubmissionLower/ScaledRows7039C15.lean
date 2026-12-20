import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet15 : Device := ⟨⟨143, 195, 60, 60, 26, 60, 247⟩, 419, 5⟩

private def cML_z15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 620, 645, 669, 692, 714, 735, 755, 774, 792, 809, 825, 840, 854, 867, 879, 890, 900, 909, 917, 924, 930, 935, 939, 942, 944]
private def rIL_z15 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916]
private theorem hMF_z15 : cFastB 60 60 26 255 60 60 = 945 := by decide +kernel
private theorem hsB_z15 : Nat.sqrt 945 = 30 := by decide +kernel
private theorem hML_z15 : buildCMid 60 60 26 255 (nmin (195 + 1) 60) 0 = cML_z15 := by decide +kernel
private theorem hRL_z15 : buildRInf 5 945 200 1 = rIL_z15 := by decide +kernel
private theorem hPK_z15_0 : pluckerChunk 195 60 60 26 255 5 30 cML_z15 rIL_z15 945 40 275 0 0 = (1026151, 9246949) := by decide +kernel
private theorem hPK_z15_1 : pluckerChunk 195 60 60 26 255 5 30 cML_z15 rIL_z15 945 40 235 1026151 9246949 = (5947495, 85617127) := by decide +kernel
private theorem hPK_z15_2 : pluckerChunk 195 60 60 26 255 5 30 cML_z15 rIL_z15 945 40 195 5947495 85617127 = (10565098, 283317813) := by decide +kernel
private theorem hPK_z15_3 : pluckerChunk 195 60 60 26 255 5 30 cML_z15 rIL_z15 945 40 155 10565098 283317813 = (13684358, 538421833) := by decide +kernel
private theorem hPK_z15_4 : pluckerChunk 195 60 60 26 255 5 30 cML_z15 rIL_z15 945 40 115 13684358 538421833 = (15292228, 731681631) := by decide +kernel
private theorem hPK_z15_5 : pluckerChunk 195 60 60 26 255 5 30 cML_z15 rIL_z15 945 40 75 15292228 731681631 = (15614318, 781410169) := by decide +kernel
private theorem hPK_z15_6 : pluckerChunk 195 60 60 26 255 5 30 cML_z15 rIL_z15 945 40 35 15614318 781410169 = (15614347, 781415743) := by decide +kernel
private theorem hPK_z15_7 : pluckerChunk 195 60 60 26 255 5 30 cML_z15 rIL_z15 945 35 0 15614347 781415743 = (15614347, 781415743) := by decide +kernel
private theorem hPK_z15 : pluckerUGFast 195 60 60 26 255 5 = (15614347, 781415743) := by
  apply pluckerUGFast_of_chunk hMF_z15 hsB_z15 hML_z15 hRL_z15
  rw [show 60 + 255 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_z15_0]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_z15_1]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_z15_2]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_z15_3]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_z15_4]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_z15_5]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_z15_6]
  exact hPK_z15_7
private def cML_v15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 620, 645, 669, 692, 714, 735, 755, 774, 792, 809, 825, 840, 854, 867, 879, 890, 900, 909, 917, 924, 930, 935, 939, 942, 944]
private def rIL_v15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem hMF_v15 : cFastB 60 60 26 255 60 60 = 945 := by decide +kernel
private theorem hsB_v15 : Nat.sqrt 945 = 30 := by decide +kernel
private theorem hML_v15 : buildCMid 60 60 26 255 (nmin (195 + 1) 60) 0 = cML_v15 := by decide +kernel
private theorem hRL_v15 : buildRInf 60 945 200 1 = rIL_v15 := by decide +kernel
private theorem hTS_v15 : triStatsFast 195 60 60 26 = (156870, 17571015, 6047874) := by decide +kernel
private theorem hTR_v15_0 : triRankChunk 143 60 60 26 80 116 0 = 715440 := by decide +kernel
private theorem hTR_v15_1 : triRankChunk 143 60 60 26 80 36 715440 = 5574729 := by decide +kernel
private theorem hTR_v15_2 : triRankChunk 143 60 60 26 36 0 5574729 = 6541374 := by decide +kernel
private theorem hTR_v15 : triRankFastB 143 195 60 60 26 = 6541374 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 80 + 116 by decide, triRankChunk_add, Nat.zero_add, hTR_v15_0]
  rw [show 116 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_v15_1]
  exact hTR_v15_2
private theorem hPK_v15_0 : pluckerChunk 195 60 60 26 255 60 30 cML_v15 rIL_v15 945 40 275 0 0 = (698901, 44750109) := by decide +kernel
private theorem hPK_v15_1 : pluckerChunk 195 60 60 26 255 60 30 cML_v15 rIL_v15 945 40 235 698901 44750109 = (3770530, 267625855) := by decide +kernel
private theorem hPK_v15_2 : pluckerChunk 195 60 60 26 255 60 30 cML_v15 rIL_v15 945 40 195 3770530 267625855 = (5987950, 502347835) := by decide +kernel
private theorem hPK_v15_3 : pluckerChunk 195 60 60 26 255 60 30 cML_v15 rIL_v15 945 40 155 5987950 502347835 = (6717784, 606760939) := by decide +kernel
private theorem hPK_v15_4 : pluckerChunk 195 60 60 26 255 60 30 cML_v15 rIL_v15 945 40 115 6717784 606760939 = (6727264, 608456246) := by decide +kernel
private theorem hPK_v15_5 : pluckerChunk 195 60 60 26 255 60 30 cML_v15 rIL_v15 945 40 75 6727264 608456246 = (6727264, 608456246) := by decide +kernel
private theorem hPK_v15_6 : pluckerChunk 195 60 60 26 255 60 30 cML_v15 rIL_v15 945 40 35 6727264 608456246 = (6727264, 608456246) := by decide +kernel
private theorem hPK_v15_7 : pluckerChunk 195 60 60 26 255 60 30 cML_v15 rIL_v15 945 35 0 6727264 608456246 = (6727264, 608456246) := by decide +kernel
private theorem hPK_v15 : pluckerUGFast 195 60 60 26 255 60 = (6727264, 608456246) := by
  apply pluckerUGFast_of_chunk hMF_v15 hsB_v15 hML_v15 hRL_v15
  rw [show 60 + 255 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_v15_0]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_v15_1]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_v15_2]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_v15_3]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_v15_4]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_v15_5]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_v15_6]
  exact hPK_v15_7

theorem entry15_2901 : proved 2901 3322 sheet15 := by
  change skewCheck 2901 3322 419 5 ⟨143, 195, 60, 60, 26, 60, 247⟩ = true
  exact skewCheck_of_vals hTS_v15 hTR_v15 hPK_z15 hPK_v15 (by decide +kernel)


theorem entry15_3001 : proved 3001 3322 sheet15 := by
  change skewCheck 3001 3322 419 5 ⟨143, 195, 60, 60, 26, 60, 247⟩ = true
  exact skewCheck_of_vals hTS_v15 hTR_v15 hPK_z15 hPK_v15 (by decide +kernel)


theorem entry15_3201 : proved 3201 3322 sheet15 := by
  change skewCheck 3201 3322 419 5 ⟨143, 195, 60, 60, 26, 60, 247⟩ = true
  exact skewCheck_of_vals hTS_v15 hTR_v15 hPK_z15 hPK_v15 (by decide +kernel)

def sheet31 : Device := ⟨⟨100, 137, 40, 40, 14, 14, 153⟩, 8500000, 14⟩

private def cML_z31 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 300, 314, 327, 339, 350, 360, 369, 377, 384, 390, 395, 399, 402, 404]
private def rIL_z31 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387]
private theorem hMF_z31 : cFastB 40 40 14 177 40 40 = 405 := by decide +kernel
private theorem hsB_z31 : Nat.sqrt 405 = 20 := by decide +kernel
private theorem hML_z31 : buildCMid 40 40 14 177 (nmin (137 + 1) 40) 0 = cML_z31 := by decide +kernel
private theorem hRL_z31 : buildRInf 14 405 200 1 = rIL_z31 := by decide +kernel
private theorem hPK_z31_0 : pluckerChunk 137 40 40 14 177 14 20 cML_z31 rIL_z31 405 40 177 0 0 = (613790, 11175101) := by decide +kernel
private theorem hPK_z31_1 : pluckerChunk 137 40 40 14 177 14 20 cML_z31 rIL_z31 405 40 137 613790 11175101 = (1890371, 59437285) := by decide +kernel
private theorem hPK_z31_2 : pluckerChunk 137 40 40 14 177 14 20 cML_z31 rIL_z31 405 40 97 1890371 59437285 = (2519351, 107441305) := by decide +kernel
private theorem hPK_z31_3 : pluckerChunk 137 40 40 14 177 14 20 cML_z31 rIL_z31 405 40 57 2519351 107441305 = (2597996, 115978546) := by decide +kernel
private theorem hPK_z31_4 : pluckerChunk 137 40 40 14 177 14 20 cML_z31 rIL_z31 405 40 17 2597996 115978546 = (2597996, 115978546) := by decide +kernel
private theorem hPK_z31_5 : pluckerChunk 137 40 40 14 177 14 20 cML_z31 rIL_z31 405 17 0 2597996 115978546 = (2597996, 115978546) := by decide +kernel
private theorem hPK_z31 : pluckerUGFast 137 40 40 14 177 14 = (2597996, 115978546) := by
  apply pluckerUGFast_of_chunk hMF_z31 hsB_z31 hML_z31 hRL_z31
  rw [show 40 + 177 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_z31_0]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_z31_1]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_z31_2]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_z31_3]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_z31_4]
  exact hPK_z31_5
private def cML_v31 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 300, 314, 327, 339, 350, 360, 369, 377, 384, 390, 395, 399, 402, 404]
private def rIL_v31 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387]
private theorem hMF_v31 : cFastB 40 40 14 177 40 40 = 405 := by decide +kernel
private theorem hsB_v31 : Nat.sqrt 405 = 20 := by decide +kernel
private theorem hML_v31 : buildCMid 40 40 14 177 (nmin (137 + 1) 40) 0 = cML_v31 := by decide +kernel
private theorem hRL_v31 : buildRInf 14 405 200 1 = rIL_v31 := by decide +kernel
private theorem hTS_v31 : triStatsFast 137 40 40 14 = (47790, 3735450, 1192120) := by decide +kernel
private theorem hTR_v31_0 : triRankChunk 100 40 40 14 80 58 0 = 440891 := by decide +kernel
private theorem hTR_v31_1 : triRankChunk 100 40 40 14 58 0 440891 = 1403441 := by decide +kernel
private theorem hTR_v31 : triRankFastB 100 137 40 40 14 = 1403441 := by
  apply triRankFastB_of_chunk
  rw [show 137 + 1 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_v31_0]
  exact hTR_v31_1
private theorem hPK_v31_0 : pluckerChunk 137 40 40 14 177 14 20 cML_v31 rIL_v31 405 40 177 0 0 = (613790, 11175101) := by decide +kernel
private theorem hPK_v31_1 : pluckerChunk 137 40 40 14 177 14 20 cML_v31 rIL_v31 405 40 137 613790 11175101 = (1890371, 59437285) := by decide +kernel
private theorem hPK_v31_2 : pluckerChunk 137 40 40 14 177 14 20 cML_v31 rIL_v31 405 40 97 1890371 59437285 = (2519351, 107441305) := by decide +kernel
private theorem hPK_v31_3 : pluckerChunk 137 40 40 14 177 14 20 cML_v31 rIL_v31 405 40 57 2519351 107441305 = (2597996, 115978546) := by decide +kernel
private theorem hPK_v31_4 : pluckerChunk 137 40 40 14 177 14 20 cML_v31 rIL_v31 405 40 17 2597996 115978546 = (2597996, 115978546) := by decide +kernel
private theorem hPK_v31_5 : pluckerChunk 137 40 40 14 177 14 20 cML_v31 rIL_v31 405 17 0 2597996 115978546 = (2597996, 115978546) := by decide +kernel
private theorem hPK_v31 : pluckerUGFast 137 40 40 14 177 14 = (2597996, 115978546) := by
  apply pluckerUGFast_of_chunk hMF_v31 hsB_v31 hML_v31 hRL_v31
  rw [show 40 + 177 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_v31_0]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_v31_1]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_v31_2]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_v31_3]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_v31_4]
  exact hPK_v31_5

theorem entry31_2601 : proved 2601 2900 sheet31 := by
  change skewCheck 2601 2900 8500000 14 ⟨100, 137, 40, 40, 14, 14, 153⟩ = true
  exact skewCheck_of_vals hTS_v31 hTR_v31 hPK_z31 hPK_v31 (by decide +kernel)

def sheet47 : Device := ⟨⟨82, 113, 31, 31, 12, 21, 528⟩, 8500000, 10⟩

private def cML_z47 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_z47 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255]
private theorem hMF_z47 : cFastB 31 31 12 144 31 31 = 260 := by decide +kernel
private theorem hsB_z47 : Nat.sqrt 260 = 16 := by decide +kernel
private theorem hML_z47 : buildCMid 31 31 12 144 (nmin (113 + 1) 31) 0 = cML_z47 := by decide +kernel
private theorem hRL_z47 : buildRInf 10 260 200 1 = rIL_z47 := by decide +kernel
private theorem hPK_z47_0 : pluckerChunk 113 31 31 12 144 10 16 cML_z47 rIL_z47 260 40 135 0 0 = (441495, 6829229) := by decide +kernel
private theorem hPK_z47_1 : pluckerChunk 113 31 31 12 144 10 16 cML_z47 rIL_z47 260 40 95 441495 6829229 = (1022295, 30339829) := by decide +kernel
private theorem hPK_z47_2 : pluckerChunk 113 31 31 12 144 10 16 cML_z47 rIL_z47 260 40 55 1022295 30339829 = (1192245, 43194477) := by decide +kernel
private theorem hPK_z47_3 : pluckerChunk 113 31 31 12 144 10 16 cML_z47 rIL_z47 260 40 15 1192245 43194477 = (1192355, 43206453) := by decide +kernel
private theorem hPK_z47_4 : pluckerChunk 113 31 31 12 144 10 16 cML_z47 rIL_z47 260 15 0 1192355 43206453 = (1192355, 43206453) := by decide +kernel
private theorem hPK_z47 : pluckerUGFast 113 31 31 12 144 10 = (1192355, 43206453) := by
  apply pluckerUGFast_of_chunk hMF_z47 hsB_z47 hML_z47 hRL_z47
  rw [show 31 + 144 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_z47_0]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_z47_1]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_z47_2]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_z47_3]
  exact hPK_z47_4
private def cML_v47 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_v47 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243]
private theorem hMF_v47 : cFastB 31 31 12 144 31 31 = 260 := by decide +kernel
private theorem hsB_v47 : Nat.sqrt 260 = 16 := by decide +kernel
private theorem hML_v47 : buildCMid 31 31 12 144 (nmin (113 + 1) 31) 0 = cML_v47 := by decide +kernel
private theorem hRL_v47 : buildRInf 21 260 200 1 = rIL_v47 := by decide +kernel
private theorem hTS_v47 : triStatsFast 113 31 31 12 = (25610, 1639300, 502476) := by decide +kernel
private theorem hTR_v47_0 : triRankChunk 82 31 31 12 80 34 0 = 335244 := by decide +kernel
private theorem hTR_v47_1 : triRankChunk 82 31 31 12 34 0 335244 = 619164 := by decide +kernel
private theorem hTR_v47 : triRankFastB 82 113 31 31 12 = 619164 := by
  apply triRankFastB_of_chunk
  rw [show 113 + 1 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_v47_0]
  exact hTR_v47_1
private theorem hPK_v47_0 : pluckerChunk 113 31 31 12 144 21 16 cML_v47 rIL_v47 260 40 135 0 0 = (383891, 10203647) := by decide +kernel
private theorem hPK_v47_1 : pluckerChunk 113 31 31 12 144 21 16 cML_v47 rIL_v47 260 40 95 383891 10203647 = (845731, 33943167) := by decide +kernel
private theorem hPK_v47_2 : pluckerChunk 113 31 31 12 144 21 16 cML_v47 rIL_v47 260 40 55 845731 33943167 = (925672, 40640589) := by decide +kernel
private theorem hPK_v47_3 : pluckerChunk 113 31 31 12 144 21 16 cML_v47 rIL_v47 260 40 15 925672 40640589 = (925672, 40640589) := by decide +kernel
private theorem hPK_v47_4 : pluckerChunk 113 31 31 12 144 21 16 cML_v47 rIL_v47 260 15 0 925672 40640589 = (925672, 40640589) := by decide +kernel
private theorem hPK_v47 : pluckerUGFast 113 31 31 12 144 21 = (925672, 40640589) := by
  apply pluckerUGFast_of_chunk hMF_v47 hsB_v47 hML_v47 hRL_v47
  rw [show 31 + 144 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_v47_0]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_v47_1]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_v47_2]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_v47_3]
  exact hPK_v47_4

theorem entry47_2901 : proved 2901 3322 sheet47 := by
  change skewCheck 2901 3322 8500000 10 ⟨82, 113, 31, 31, 12, 21, 528⟩ = true
  exact skewCheck_of_vals hTS_v47 hTR_v47 hPK_z47 hPK_v47 (by decide +kernel)

def sheet63 : Device := ⟨⟨67, 92, 26, 26, 9, 5, 115⟩, 25000, 9⟩

private def cML_z63 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_z63 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171]
private theorem hMF_z63 : cFastB 26 26 9 118 26 26 = 180 := by decide +kernel
private theorem hsB_z63 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem hML_z63 : buildCMid 26 26 9 118 (nmin (92 + 1) 26) 0 = cML_z63 := by decide +kernel
private theorem hRL_z63 : buildRInf 9 180 200 1 = rIL_z63 := by decide +kernel
private theorem hPK_z63_0 : pluckerChunk 92 26 26 9 118 9 13 cML_z63 rIL_z63 180 40 104 0 0 = (274254, 4411176) := by decide +kernel
private theorem hPK_z63_1 : pluckerChunk 92 26 26 9 118 9 13 cML_z63 rIL_z63 180 40 64 274254 4411176 = (515934, 14744496) := by decide +kernel
private theorem hPK_z63_2 : pluckerChunk 92 26 26 9 118 9 13 cML_z63 rIL_z63 180 40 24 515934 14744496 = (533868, 16051702) := by decide +kernel
private theorem hPK_z63_3 : pluckerChunk 92 26 26 9 118 9 13 cML_z63 rIL_z63 180 24 0 533868 16051702 = (533868, 16051702) := by decide +kernel
private theorem hPK_z63 : pluckerUGFast 92 26 26 9 118 9 = (533868, 16051702) := by
  apply pluckerUGFast_of_chunk hMF_z63 hsB_z63 hML_z63 hRL_z63
  rw [show 26 + 118 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_z63_0]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_z63_1]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_z63_2]
  exact hPK_z63_3
private def cML_v63 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_v63 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165]
private theorem hMF_v63 : cFastB 26 26 9 118 26 26 = 180 := by decide +kernel
private theorem hsB_v63 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem hML_v63 : buildCMid 26 26 9 118 (nmin (92 + 1) 26) 0 = cML_v63 := by decide +kernel
private theorem hRL_v63 : buildRInf 5 180 200 1 = rIL_v63 := by decide +kernel
private theorem hTS_v63 : triStatsFast 92 26 26 9 = (14400, 752835, 232470) := by decide +kernel
private theorem hTR_v63_0 : triRankChunk 67 26 26 9 80 13 0 = 259435 := by decide +kernel
private theorem hTR_v63_1 : triRankChunk 67 26 26 9 13 0 259435 = 285270 := by decide +kernel
private theorem hTR_v63 : triRankFastB 67 92 26 26 9 = 285270 := by
  apply triRankFastB_of_chunk
  rw [show 92 + 1 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_v63_0]
  exact hTR_v63_1
private theorem hPK_v63_0 : pluckerChunk 92 26 26 9 118 5 13 cML_v63 rIL_v63 180 40 104 0 0 = (293102, 3426006) := by decide +kernel
private theorem hPK_v63_1 : pluckerChunk 92 26 26 9 118 5 13 cML_v63 rIL_v63 180 40 64 293102 3426006 = (571902, 14019406) := by decide +kernel
private theorem hPK_v63_2 : pluckerChunk 92 26 26 9 118 5 13 cML_v63 rIL_v63 180 40 24 571902 14019406 = (605462, 16330816) := by decide +kernel
private theorem hPK_v63_3 : pluckerChunk 92 26 26 9 118 5 13 cML_v63 rIL_v63 180 24 0 605462 16330816 = (605462, 16330816) := by decide +kernel
private theorem hPK_v63 : pluckerUGFast 92 26 26 9 118 5 = (605462, 16330816) := by
  apply pluckerUGFast_of_chunk hMF_v63 hsB_v63 hML_v63 hRL_v63
  rw [show 26 + 118 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_v63_0]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_v63_1]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_v63_2]
  exact hPK_v63_3

theorem entry63_2901 : proved 2901 3322 sheet63 := by
  change skewCheck 2901 3322 25000 9 ⟨67, 92, 26, 26, 9, 5, 115⟩ = true
  exact skewCheck_of_vals hTS_v63 hTR_v63 hPK_z63 hPK_v63 (by decide +kernel)

def sheet79 : Device := ⟨⟨52, 71, 20, 20, 7, 13, 261⟩, 269, 0⟩

private def cML_z79 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_z79 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem hMF_z79 : cFastB 20 20 7 91 20 20 = 112 := by decide +kernel
private theorem hsB_z79 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem hML_z79 : buildCMid 20 20 7 91 (nmin (71 + 1) 20) 0 = cML_z79 := by decide +kernel
private theorem hRL_z79 : buildRInf 0 112 200 1 = rIL_z79 := by decide +kernel
private theorem hPK_z79_0 : pluckerChunk 71 20 20 7 91 0 10 cML_z79 rIL_z79 112 40 71 0 0 = (168818, 1183281) := by decide +kernel
private theorem hPK_z79_1 : pluckerChunk 71 20 20 7 91 0 10 cML_z79 rIL_z79 112 40 31 168818 1183281 = (277138, 4683955) := by decide +kernel
private theorem hPK_z79_2 : pluckerChunk 71 20 20 7 91 0 10 cML_z79 rIL_z79 112 31 0 277138 4683955 = (279270, 4813651) := by decide +kernel
private theorem hPK_z79 : pluckerUGFast 71 20 20 7 91 0 = (279270, 4813651) := by
  apply pluckerUGFast_of_chunk hMF_z79 hsB_z79 hML_z79 hRL_z79
  rw [show 20 + 91 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_z79_0]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_z79_1]
  exact hPK_z79_2
private def cML_v79 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_v79 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem hMF_v79 : cFastB 20 20 7 91 20 20 = 112 := by decide +kernel
private theorem hsB_v79 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem hML_v79 : buildCMid 20 20 7 91 (nmin (71 + 1) 20) 0 = cML_v79 := by decide +kernel
private theorem hRL_v79 : buildRInf 13 112 200 1 = rIL_v79 := by decide +kernel
private theorem hTS_v79 : triStatsFast 71 20 20 7 = (6944, 280028, 86128) := by decide +kernel
private theorem hTR_v79_0 : triRankChunk 52 20 20 7 72 0 0 = 107996 := by decide +kernel
private theorem hTR_v79 : triRankFastB 52 71 20 20 7 = 107996 := by
  apply triRankFastB_of_chunk
  exact hTR_v79_0
private theorem hPK_v79_0 : pluckerChunk 71 20 20 7 91 13 10 cML_v79 rIL_v79 112 40 71 0 0 = (121201, 2654164) := by decide +kernel
private theorem hPK_v79_1 : pluckerChunk 71 20 20 7 91 13 10 cML_v79 rIL_v79 112 40 31 121201 2654164 = (159907, 4405945) := by decide +kernel
private theorem hPK_v79_2 : pluckerChunk 71 20 20 7 91 13 10 cML_v79 rIL_v79 112 31 0 159907 4405945 = (159907, 4405945) := by decide +kernel
private theorem hPK_v79 : pluckerUGFast 71 20 20 7 91 13 = (159907, 4405945) := by
  apply pluckerUGFast_of_chunk hMF_v79 hsB_v79 hML_v79 hRL_v79
  rw [show 20 + 91 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_v79_0]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_v79_1]
  exact hPK_v79_2

theorem entry79_2901 : proved 2901 3322 sheet79 := by
  change skewCheck 2901 3322 269 0 ⟨52, 71, 20, 20, 7, 13, 261⟩ = true
  exact skewCheck_of_vals hTS_v79 hTR_v79 hPK_z79 hPK_v79 (by decide +kernel)

def sheet95 : Device := ⟨⟨46, 63, 18, 18, 6, 1, 119⟩, 25000, 6⟩

private def cML_z95 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_z95 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81]
private theorem hMF_z95 : cFastB 18 18 6 81 18 18 = 91 := by decide +kernel
private theorem hsB_z95 : Nat.sqrt 91 = 9 := by decide +kernel
private theorem hML_z95 : buildCMid 18 18 6 81 (nmin (63 + 1) 18) 0 = cML_z95 := by decide +kernel
private theorem hRL_z95 : buildRInf 6 91 200 1 = rIL_z95 := by decide +kernel
private theorem hPK_z95_0 : pluckerChunk 63 18 18 6 81 6 9 cML_z95 rIL_z95 91 40 59 0 0 = (100895, 1561592) := by decide +kernel
private theorem hPK_z95_1 : pluckerChunk 63 18 18 6 81 6 9 cML_z95 rIL_z95 91 40 19 100895 1561592 = (128633, 2650229) := by decide +kernel
private theorem hPK_z95_2 : pluckerChunk 63 18 18 6 81 6 9 cML_z95 rIL_z95 91 19 0 128633 2650229 = (128633, 2650229) := by decide +kernel
private theorem hPK_z95 : pluckerUGFast 63 18 18 6 81 6 = (128633, 2650229) := by
  apply pluckerUGFast_of_chunk hMF_z95 hsB_z95 hML_z95 hRL_z95
  rw [show 18 + 81 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_z95_0]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_z95_1]
  exact hPK_z95_2
private def cML_v95 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_v95 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem hMF_v95 : cFastB 18 18 6 81 18 18 = 91 := by decide +kernel
private theorem hsB_v95 : Nat.sqrt 91 = 9 := by decide +kernel
private theorem hML_v95 : buildCMid 18 18 6 81 (nmin (63 + 1) 18) 0 = cML_v95 := by decide +kernel
private theorem hRL_v95 : buildRInf 1 91 200 1 = rIL_v95 := by decide +kernel
private theorem hTS_v95 : triStatsFast 63 18 18 6 = (5005, 179361, 55342) := by decide +kernel
private theorem hTR_v95_0 : triRankChunk 46 18 18 6 64 0 0 = 68600 := by decide +kernel
private theorem hTR_v95 : triRankFastB 46 63 18 18 6 = 68600 := by
  apply triRankFastB_of_chunk
  exact hTR_v95_0
private theorem hPK_v95_0 : pluckerChunk 63 18 18 6 81 1 9 cML_v95 rIL_v95 91 40 59 0 0 = (118257, 1099152) := by decide +kernel
private theorem hPK_v95_1 : pluckerChunk 63 18 18 6 81 1 9 cML_v95 rIL_v95 91 40 19 118257 1099152 = (166532, 2732166) := by decide +kernel
private theorem hPK_v95_2 : pluckerChunk 63 18 18 6 81 1 9 cML_v95 rIL_v95 91 19 0 166532 2732166 = (166532, 2732166) := by decide +kernel
private theorem hPK_v95 : pluckerUGFast 63 18 18 6 81 1 = (166532, 2732166) := by
  apply pluckerUGFast_of_chunk hMF_v95 hsB_v95 hML_v95 hRL_v95
  rw [show 18 + 81 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_v95_0]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_v95_1]
  exact hPK_v95_2

theorem entry95_2901 : proved 2901 3322 sheet95 := by
  change skewCheck 2901 3322 25000 6 ⟨46, 63, 18, 18, 6, 1, 119⟩ = true
  exact skewCheck_of_vals hTS_v95 hTR_v95 hPK_z95 hPK_v95 (by decide +kernel)

def sheet111 : Device := ⟨⟨36, 49, 14, 14, 5, 1, 99⟩, 97, 0⟩

private def cML_z111 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_z111 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem hMF_z111 : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem hsB_z111 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem hML_z111 : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_z111 := by decide +kernel
private theorem hRL_z111 : buildRInf 0 60 200 1 = rIL_z111 := by decide +kernel
private theorem hPK_z111_0 : pluckerChunk 49 14 14 5 63 0 7 cML_z111 rIL_z111 60 40 37 0 0 = (61270, 538967) := by decide +kernel
private theorem hPK_z111_1 : pluckerChunk 49 14 14 5 63 0 7 cML_z111 rIL_z111 60 37 0 61270 538967 = (71782, 865907) := by decide +kernel
private theorem hPK_z111 : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk hMF_z111 hsB_z111 hML_z111 hRL_z111
  rw [show 14 + 63 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_z111_0]
  exact hPK_z111_1
private def cML_v111 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_v111 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem hMF_v111 : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem hsB_v111 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem hML_v111 : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_v111 := by decide +kernel
private theorem hRL_v111 : buildRInf 1 60 200 1 = rIL_v111 := by decide +kernel
private theorem hTS_v111 : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := by decide +kernel
private theorem hTR_v111_0 : triRankChunk 36 14 14 5 50 0 0 = 28020 := by decide +kernel
private theorem hTR_v111 : triRankFastB 36 49 14 14 5 = 28020 := by
  apply triRankFastB_of_chunk
  exact hTR_v111_0
private theorem hPK_v111_0 : pluckerChunk 49 14 14 5 63 1 7 cML_v111 rIL_v111 60 40 37 0 0 = (57736, 598529) := by decide +kernel
private theorem hPK_v111_1 : pluckerChunk 49 14 14 5 63 1 7 cML_v111 rIL_v111 60 37 0 57736 598529 = (65757, 861247) := by decide +kernel
private theorem hPK_v111 : pluckerUGFast 49 14 14 5 63 1 = (65757, 861247) := by
  apply pluckerUGFast_of_chunk hMF_v111 hsB_v111 hML_v111 hRL_v111
  rw [show 14 + 63 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_v111_0]
  exact hPK_v111_1

theorem entry111_2901 : proved 2901 3322 sheet111 := by
  change skewCheck 2901 3322 97 0 ⟨36, 49, 14, 14, 5, 1, 99⟩ = true
  exact skewCheck_of_vals hTS_v111 hTR_v111 hPK_z111 hPK_v111 (by decide +kernel)


end Koala7039.Projection.Cases
