import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet13 : Device := ⟨⟨146, 199, 62, 62, 27, 31, 159⟩, 25000, 20⟩

private def cML_z13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 657, 683, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005, 1007]
private def rIL_z13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814, 852, 891, 930, 970]
private theorem hMF_z13 : cFastB 62 62 27 261 62 62 = 1008 := by decide +kernel
private theorem hsB_z13 : Nat.sqrt 1008 = 31 := by decide +kernel
private theorem hML_z13 : buildCMid 62 62 27 261 (nmin (199 + 1) 62) 0 = cML_z13 := by decide +kernel
private theorem hRL_z13 : buildRInf 20 1008 200 1 = rIL_z13 := by decide +kernel
private theorem hPK_z13_0 : pluckerChunk 199 62 62 27 261 20 31 cML_z13 rIL_z13 1008 40 283 0 0 = (960701, 23070185) := by decide +kernel
private theorem hPK_z13_1 : pluckerChunk 199 62 62 27 261 20 31 cML_z13 rIL_z13 1008 40 243 960701 23070185 = (5638528, 170583579) := by decide +kernel
private theorem hPK_z13_2 : pluckerChunk 199 62 62 27 261 20 31 cML_z13 rIL_z13 1008 40 203 5638528 170583579 = (9845648, 438883139) := by decide +kernel
private theorem hPK_z13_3 : pluckerChunk 199 62 62 27 261 20 31 cML_z13 rIL_z13 1008 40 163 9845648 438883139 = (12439968, 706677099) := by decide +kernel
private theorem hPK_z13_4 : pluckerChunk 199 62 62 27 261 20 31 cML_z13 rIL_z13 1008 40 123 12439968 706677099 = (13433643, 846801561) := by decide +kernel
private theorem hPK_z13_5 : pluckerChunk 199 62 62 27 261 20 31 cML_z13 rIL_z13 1008 40 83 13433643 846801561 = (13476741, 854348273) := by decide +kernel
private theorem hPK_z13_6 : pluckerChunk 199 62 62 27 261 20 31 cML_z13 rIL_z13 1008 40 43 13476741 854348273 = (13476741, 854348273) := by decide +kernel
private theorem hPK_z13_7 : pluckerChunk 199 62 62 27 261 20 31 cML_z13 rIL_z13 1008 40 3 13476741 854348273 = (13476741, 854348273) := by decide +kernel
private theorem hPK_z13_8 : pluckerChunk 199 62 62 27 261 20 31 cML_z13 rIL_z13 1008 3 0 13476741 854348273 = (13476741, 854348273) := by decide +kernel
private theorem hPK_z13 : pluckerUGFast 199 62 62 27 261 20 = (13476741, 854348273) := by
  apply pluckerUGFast_of_chunk hMF_z13 hsB_z13 hML_z13 hRL_z13
  rw [show 62 + 261 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_z13_0]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_z13_1]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_z13_2]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_z13_3]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_z13_4]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_z13_5]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_z13_6]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_z13_7]
  exact hPK_z13_8
private def cML_v13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 657, 683, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005, 1007]
private def rIL_v13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 816, 864, 913, 962]
private theorem hMF_v13 : cFastB 62 62 27 261 62 62 = 1008 := by decide +kernel
private theorem hsB_v13 : Nat.sqrt 1008 = 31 := by decide +kernel
private theorem hML_v13 : buildCMid 62 62 27 261 (nmin (199 + 1) 62) 0 = cML_v13 := by decide +kernel
private theorem hRL_v13 : buildRInf 31 1008 200 1 = rIL_v13 := by decide +kernel
private theorem hTS_v13 : triStatsFast 199 62 62 27 = (170352, 19503204, 6788586) := by decide +kernel
private theorem hTR_v13_0 : triRankChunk 146 62 62 27 80 120 0 = 755882 := by decide +kernel
private theorem hTR_v13_1 : triRankChunk 146 62 62 27 80 40 755882 = 5941783 := by decide +kernel
private theorem hTR_v13_2 : triRankChunk 146 62 62 27 40 0 5941783 = 7239969 := by decide +kernel
private theorem hTR_v13 : triRankFastB 146 199 62 62 27 = 7239969 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_v13_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_v13_1]
  exact hTR_v13_2
private theorem hPK_v13_0 : pluckerChunk 199 62 62 27 261 31 31 cML_v13 rIL_v13 1008 40 283 0 0 = (895251, 31348917) := by decide +kernel
private theorem hPK_v13_1 : pluckerChunk 199 62 62 27 261 31 31 cML_v13 rIL_v13 1008 40 243 895251 31348917 = (5193345, 215523619) := by decide +kernel
private theorem hPK_v13_2 : pluckerChunk 199 62 62 27 261 31 31 cML_v13 rIL_v13 1008 40 203 5193345 215523619 = (8921225, 497465539) := by decide +kernel
private theorem hPK_v13_3 : pluckerChunk 199 62 62 27 261 31 31 cML_v13 rIL_v13 1008 40 163 8921225 497465539 = (11036305, 740562659) := by decide +kernel
private theorem hPK_v13_4 : pluckerChunk 199 62 62 27 261 31 31 cML_v13 rIL_v13 1008 40 123 11036305 740562659 = (11604121, 826496257) := by decide +kernel
private theorem hPK_v13_5 : pluckerChunk 199 62 62 27 261 31 31 cML_v13 rIL_v13 1008 40 83 11604121 826496257 = (11605070, 826676929) := by decide +kernel
private theorem hPK_v13_6 : pluckerChunk 199 62 62 27 261 31 31 cML_v13 rIL_v13 1008 40 43 11605070 826676929 = (11605070, 826676929) := by decide +kernel
private theorem hPK_v13_7 : pluckerChunk 199 62 62 27 261 31 31 cML_v13 rIL_v13 1008 40 3 11605070 826676929 = (11605070, 826676929) := by decide +kernel
private theorem hPK_v13_8 : pluckerChunk 199 62 62 27 261 31 31 cML_v13 rIL_v13 1008 3 0 11605070 826676929 = (11605070, 826676929) := by decide +kernel
private theorem hPK_v13 : pluckerUGFast 199 62 62 27 261 31 = (11605070, 826676929) := by
  apply pluckerUGFast_of_chunk hMF_v13 hsB_v13 hML_v13 hRL_v13
  rw [show 62 + 261 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_v13_0]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_v13_1]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_v13_2]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_v13_3]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_v13_4]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_v13_5]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_v13_6]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_v13_7]
  exact hPK_v13_8

theorem entry13_2031 : proved 2031 2600 sheet13 := by
  change skewCheck 2031 2600 25000 20 ⟨146, 199, 62, 62, 27, 31, 159⟩ = true
  exact skewCheck_of_vals hTS_v13 hTR_v13 hPK_z13 hPK_v13 (by decide +kernel)

def sheet29 : Device := ⟨⟨110, 150, 46, 46, 20, 46, 295⟩, 399, 3⟩

private def cML_z29 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_z29 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558]
private theorem hMF_z29 : cFastB 46 46 20 196 46 46 = 567 := by decide +kernel
private theorem hsB_z29 : Nat.sqrt 567 = 23 := by decide +kernel
private theorem hML_z29 : buildCMid 46 46 20 196 (nmin (150 + 1) 46) 0 = cML_z29 := by decide +kernel
private theorem hRL_z29 : buildRInf 3 567 200 1 = rIL_z29 := by decide +kernel
private theorem hPK_z29_0 : pluckerChunk 150 46 46 20 196 3 23 cML_z29 rIL_z29 567 40 202 0 0 = (770301, 5410620) := by decide +kernel
private theorem hPK_z29_1 : pluckerChunk 150 46 46 20 196 3 23 cML_z29 rIL_z29 567 40 162 770301 5410620 = (3205206, 49704357) := by decide +kernel
private theorem hPK_z29_2 : pluckerChunk 150 46 46 20 196 3 23 cML_z29 rIL_z29 567 40 122 3205206 49704357 = (4863091, 137544159) := by decide +kernel
private theorem hPK_z29_3 : pluckerChunk 150 46 46 20 196 3 23 cML_z29 rIL_z29 567 40 82 4863091 137544159 = (5615246, 205771337) := by decide +kernel
private theorem hPK_z29_4 : pluckerChunk 150 46 46 20 196 3 23 cML_z29 rIL_z29 567 40 42 5615246 205771337 = (5693856, 215374718) := by decide +kernel
private theorem hPK_z29_5 : pluckerChunk 150 46 46 20 196 3 23 cML_z29 rIL_z29 567 40 2 5693856 215374718 = (5693856, 215374718) := by decide +kernel
private theorem hPK_z29_6 : pluckerChunk 150 46 46 20 196 3 23 cML_z29 rIL_z29 567 2 0 5693856 215374718 = (5693856, 215374718) := by decide +kernel
private theorem hPK_z29 : pluckerUGFast 150 46 46 20 196 3 = (5693856, 215374718) := by
  apply pluckerUGFast_of_chunk hMF_z29 hsB_z29 hML_z29 hRL_z29
  rw [show 46 + 196 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_z29_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_z29_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_z29_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_z29_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_z29_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_z29_5]
  exact hPK_z29_6
private def cML_v29 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_v29 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547]
private theorem hMF_v29 : cFastB 46 46 20 196 46 46 = 567 := by decide +kernel
private theorem hsB_v29 : Nat.sqrt 567 = 23 := by decide +kernel
private theorem hML_v29 : buildCMid 46 46 20 196 (nmin (150 + 1) 46) 0 = cML_v29 := by decide +kernel
private theorem hRL_v29 : buildRInf 46 567 200 1 = rIL_v29 := by decide +kernel
private theorem hTS_v29 : triStatsFast 150 46 46 20 = (72576, 6250230, 2142700) := by decide +kernel
private theorem hTR_v29_0 : triRankChunk 110 46 46 20 80 71 0 = 577941 := by decide +kernel
private theorem hTR_v29_1 : triRankChunk 110 46 46 20 71 0 577941 = 2333817 := by decide +kernel
private theorem hTR_v29 : triRankFastB 110 150 46 46 20 = 2333817 := by
  apply triRankFastB_of_chunk
  rw [show 150 + 1 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_v29_0]
  exact hTR_v29_1
private theorem hPK_v29_0 : pluckerChunk 150 46 46 20 196 46 23 cML_v29 rIL_v29 567 40 202 0 0 = (514451, 25747986) := by decide +kernel
private theorem hPK_v29_1 : pluckerChunk 150 46 46 20 196 46 23 cML_v29 rIL_v29 567 40 162 514451 25747986 = (1889774, 114947630) := by decide +kernel
private theorem hPK_v29_2 : pluckerChunk 150 46 46 20 196 46 23 cML_v29 rIL_v29 567 40 122 1889774 114947630 = (2400250, 166532066) := by decide +kernel
private theorem hPK_v29_3 : pluckerChunk 150 46 46 20 196 46 23 cML_v29 rIL_v29 567 40 82 2400250 166532066 = (2409580, 167783501) := by decide +kernel
private theorem hPK_v29_4 : pluckerChunk 150 46 46 20 196 46 23 cML_v29 rIL_v29 567 40 42 2409580 167783501 = (2409580, 167783501) := by decide +kernel
private theorem hPK_v29_5 : pluckerChunk 150 46 46 20 196 46 23 cML_v29 rIL_v29 567 40 2 2409580 167783501 = (2409580, 167783501) := by decide +kernel
private theorem hPK_v29_6 : pluckerChunk 150 46 46 20 196 46 23 cML_v29 rIL_v29 567 2 0 2409580 167783501 = (2409580, 167783501) := by decide +kernel
private theorem hPK_v29 : pluckerUGFast 150 46 46 20 196 46 = (2409580, 167783501) := by
  apply pluckerUGFast_of_chunk hMF_v29 hsB_v29 hML_v29 hRL_v29
  rw [show 46 + 196 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_v29_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_v29_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_v29_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_v29_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_v29_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_v29_5]
  exact hPK_v29_6

theorem entry29_2031 : proved 2031 2600 sheet29 := by
  change skewCheck 2031 2600 399 3 ⟨110, 150, 46, 46, 20, 46, 295⟩ = true
  exact skewCheck_of_vals hTS_v29 hTR_v29 hPK_z29 hPK_v29 (by decide +kernel)

def sheet45 : Device := ⟨⟨84, 115, 35, 35, 14, 11, 107⟩, 25000, 11⟩

private def cML_z45 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327, 329]
private def rIL_z45 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308]
private theorem hMF_z45 : cFastB 35 35 14 150 35 35 = 330 := by decide +kernel
private theorem hsB_z45 : Nat.sqrt 330 = 18 := by decide +kernel
private theorem hML_z45 : buildCMid 35 35 14 150 (nmin (115 + 1) 35) 0 = cML_z45 := by decide +kernel
private theorem hRL_z45 : buildRInf 11 330 200 1 = rIL_z45 := by decide +kernel
private theorem hPK_z45_0 : pluckerChunk 115 35 35 14 150 11 18 cML_z45 rIL_z45 330 40 145 0 0 = (490353, 7624482) := by decide +kernel
private theorem hPK_z45_1 : pluckerChunk 115 35 35 14 150 11 18 cML_z45 rIL_z45 330 40 105 490353 7624482 = (1262927, 36937226) := by decide +kernel
private theorem hPK_z45_2 : pluckerChunk 115 35 35 14 150 11 18 cML_z45 rIL_z45 330 40 65 1262927 36937226 = (1511648, 55309652) := by decide +kernel
private theorem hPK_z45_3 : pluckerChunk 115 35 35 14 150 11 18 cML_z45 rIL_z45 330 40 25 1511648 55309652 = (1512869, 55439316) := by decide +kernel
private theorem hPK_z45_4 : pluckerChunk 115 35 35 14 150 11 18 cML_z45 rIL_z45 330 25 0 1512869 55439316 = (1512869, 55439316) := by decide +kernel
private theorem hPK_z45 : pluckerUGFast 115 35 35 14 150 11 = (1512869, 55439316) := by
  apply pluckerUGFast_of_chunk hMF_z45 hsB_z45 hML_z45 hRL_z45
  rw [show 35 + 150 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_z45_0]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_z45_1]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_z45_2]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_z45_3]
  exact hPK_z45_4
private def cML_v45 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327, 329]
private def rIL_v45 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308]
private theorem hMF_v45 : cFastB 35 35 14 150 35 35 = 330 := by decide +kernel
private theorem hsB_v45 : Nat.sqrt 330 = 18 := by decide +kernel
private theorem hML_v45 : buildCMid 35 35 14 150 (nmin (115 + 1) 35) 0 = cML_v45 := by decide +kernel
private theorem hRL_v45 : buildRInf 11 330 200 1 = rIL_v45 := by decide +kernel
private theorem hTS_v45 : triStatsFast 115 35 35 14 = (32505, 2143735, 721770) := by decide +kernel
private theorem hTR_v45_0 : triRankChunk 84 35 35 14 80 36 0 = 435075 := by decide +kernel
private theorem hTR_v45_1 : triRankChunk 84 35 35 14 36 0 435075 = 797360 := by decide +kernel
private theorem hTR_v45 : triRankFastB 84 115 35 35 14 = 797360 := by
  apply triRankFastB_of_chunk
  rw [show 115 + 1 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_v45_0]
  exact hTR_v45_1
private theorem hPK_v45_0 : pluckerChunk 115 35 35 14 150 11 18 cML_v45 rIL_v45 330 40 145 0 0 = (490353, 7624482) := by decide +kernel
private theorem hPK_v45_1 : pluckerChunk 115 35 35 14 150 11 18 cML_v45 rIL_v45 330 40 105 490353 7624482 = (1262927, 36937226) := by decide +kernel
private theorem hPK_v45_2 : pluckerChunk 115 35 35 14 150 11 18 cML_v45 rIL_v45 330 40 65 1262927 36937226 = (1511648, 55309652) := by decide +kernel
private theorem hPK_v45_3 : pluckerChunk 115 35 35 14 150 11 18 cML_v45 rIL_v45 330 40 25 1511648 55309652 = (1512869, 55439316) := by decide +kernel
private theorem hPK_v45_4 : pluckerChunk 115 35 35 14 150 11 18 cML_v45 rIL_v45 330 25 0 1512869 55439316 = (1512869, 55439316) := by decide +kernel
private theorem hPK_v45 : pluckerUGFast 115 35 35 14 150 11 = (1512869, 55439316) := by
  apply pluckerUGFast_of_chunk hMF_v45 hsB_v45 hML_v45 hRL_v45
  rw [show 35 + 150 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_v45_0]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_v45_1]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_v45_2]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_v45_3]
  exact hPK_v45_4

theorem entry45_3001 : proved 3001 3349 sheet45 := by
  change skewCheck 3001 3349 25000 11 ⟨84, 115, 35, 35, 14, 11, 107⟩ = true
  exact skewCheck_of_vals hTS_v45 hTR_v45 hPK_z45 hPK_v45 (by decide +kernel)

def sheet61 : Device := ⟨⟨69, 94, 30, 30, 13, 10, 87⟩, 93, 0⟩

private def cML_z61 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_z61 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240]
private theorem hMF_z61 : cFastB 30 30 13 124 30 30 = 252 := by decide +kernel
private theorem hsB_z61 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_z61 : buildCMid 30 30 13 124 (nmin (94 + 1) 30) 0 = cML_z61 := by decide +kernel
private theorem hRL_z61 : buildRInf 0 252 200 1 = rIL_z61 := by decide +kernel
private theorem hPK_z61_0 : pluckerChunk 94 30 30 13 124 0 15 cML_z61 rIL_z61 252 40 114 0 0 = (396599, 1832884) := by decide +kernel
private theorem hPK_z61_1 : pluckerChunk 94 30 30 13 124 0 15 cML_z61 rIL_z61 252 40 74 396599 1832884 = (938807, 14775781) := by decide +kernel
private theorem hPK_z61_2 : pluckerChunk 94 30 30 13 124 0 15 cML_z61 rIL_z61 252 40 34 938807 14775781 = (1092778, 23680401) := by decide +kernel
private theorem hPK_z61_3 : pluckerChunk 94 30 30 13 124 0 15 cML_z61 rIL_z61 252 34 0 1092778 23680401 = (1093047, 23704220) := by decide +kernel
private theorem hPK_z61 : pluckerUGFast 94 30 30 13 124 0 = (1093047, 23704220) := by
  apply pluckerUGFast_of_chunk hMF_z61 hsB_z61 hML_z61 hRL_z61
  rw [show 30 + 124 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_z61_0]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_z61_1]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_z61_2]
  exact hPK_z61_3
private def cML_v61 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_v61 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235]
private theorem hMF_v61 : cFastB 30 30 13 124 30 30 = 252 := by decide +kernel
private theorem hsB_v61 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_v61 : buildCMid 30 30 13 124 (nmin (94 + 1) 30) 0 = cML_v61 := by decide +kernel
private theorem hRL_v61 : buildRInf 10 252 200 1 = rIL_v61 := by decide +kernel
private theorem hTS_v61 : triStatsFast 94 30 30 13 = (20160, 1093281, 386162) := by decide +kernel
private theorem hTR_v61_0 : triRankChunk 69 30 30 13 80 15 0 = 366674 := by decide +kernel
private theorem hTR_v61_1 : triRankChunk 69 30 30 13 15 0 366674 = 406399 := by decide +kernel
private theorem hTR_v61 : triRankFastB 69 94 30 30 13 = 406399 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_v61_0]
  exact hTR_v61_1
private theorem hPK_v61_0 : pluckerChunk 94 30 30 13 124 10 15 cML_v61 rIL_v61 252 40 114 0 0 = (339517, 5308450) := by decide +kernel
private theorem hPK_v61_1 : pluckerChunk 94 30 30 13 124 10 15 cML_v61 rIL_v61 252 40 74 339517 5308450 = (708597, 20081650) := by decide +kernel
private theorem hPK_v61_2 : pluckerChunk 94 30 30 13 124 10 15 cML_v61 rIL_v61 252 40 34 708597 20081650 = (746179, 22743710) := by decide +kernel
private theorem hPK_v61_3 : pluckerChunk 94 30 30 13 124 10 15 cML_v61 rIL_v61 252 34 0 746179 22743710 = (746179, 22743710) := by decide +kernel
private theorem hPK_v61 : pluckerUGFast 94 30 30 13 124 10 = (746179, 22743710) := by
  apply pluckerUGFast_of_chunk hMF_v61 hsB_v61 hML_v61 hRL_v61
  rw [show 30 + 124 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_v61_0]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_v61_1]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_v61_2]
  exact hPK_v61_3

theorem entry61_3201 : proved 3201 3349 sheet61 := by
  change skewCheck 3201 3349 93 0 ⟨69, 94, 30, 30, 13, 10, 87⟩ = true
  exact skewCheck_of_vals hTS_v61 hTR_v61 hPK_z61 hPK_v61 (by decide +kernel)

def sheet77 : Device := ⟨⟨55, 75, 22, 22, 8, 2, 118⟩, 8500000, 8⟩

private def cML_z77 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_z77 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132]
private theorem hMF_z77 : cFastB 22 22 8 97 22 22 = 135 := by decide +kernel
private theorem hsB_z77 : Nat.sqrt 135 = 11 := by decide +kernel
private theorem hML_z77 : buildCMid 22 22 8 97 (nmin (75 + 1) 22) 0 = cML_z77 := by decide +kernel
private theorem hRL_z77 : buildRInf 8 135 200 1 = rIL_z77 := by decide +kernel
private theorem hPK_z77_0 : pluckerChunk 75 22 22 8 97 8 11 cML_z77 rIL_z77 135 40 79 0 0 = (170986, 2783199) := by decide +kernel
private theorem hPK_z77_1 : pluckerChunk 75 22 22 8 97 8 11 cML_z77 rIL_z77 135 40 39 170986 2783199 = (259736, 6466643) := by decide +kernel
private theorem hPK_z77_2 : pluckerChunk 75 22 22 8 97 8 11 cML_z77 rIL_z77 135 39 0 259736 6466643 = (259739, 6466866) := by decide +kernel
private theorem hPK_z77 : pluckerUGFast 75 22 22 8 97 8 = (259739, 6466866) := by
  apply pluckerUGFast_of_chunk hMF_z77 hsB_z77 hML_z77 hRL_z77
  rw [show 22 + 97 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_z77_0]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_z77_1]
  exact hPK_z77_2
private def cML_v77 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_v77 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem hMF_v77 : cFastB 22 22 8 97 22 22 = 135 := by decide +kernel
private theorem hsB_v77 : Nat.sqrt 135 = 11 := by decide +kernel
private theorem hML_v77 : buildCMid 22 22 8 97 (nmin (75 + 1) 22) 0 = cML_v77 := by decide +kernel
private theorem hRL_v77 : buildRInf 2 135 200 1 = rIL_v77 := by decide +kernel
private theorem hTS_v77 : triStatsFast 75 22 22 8 = (8775, 375615, 120405) := by decide +kernel
private theorem hTR_v77_0 : triRankChunk 55 22 22 8 76 0 0 = 143459 := by decide +kernel
private theorem hTR_v77 : triRankFastB 55 75 22 22 8 = 143459 := by
  apply triRankFastB_of_chunk
  exact hTR_v77_0
private theorem hPK_v77_0 : pluckerChunk 75 22 22 8 97 2 11 cML_v77 rIL_v77 135 40 79 0 0 = (196639, 1814842) := by decide +kernel
private theorem hPK_v77_1 : pluckerChunk 75 22 22 8 97 2 11 cML_v77 rIL_v77 135 40 39 196639 1814842 = (330714, 6490736) := by decide +kernel
private theorem hPK_v77_2 : pluckerChunk 75 22 22 8 97 2 11 cML_v77 rIL_v77 135 39 0 330714 6490736 = (333726, 6682702) := by decide +kernel
private theorem hPK_v77 : pluckerUGFast 75 22 22 8 97 2 = (333726, 6682702) := by
  apply pluckerUGFast_of_chunk hMF_v77 hsB_v77 hML_v77 hRL_v77
  rw [show 22 + 97 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_v77_0]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_v77_1]
  exact hPK_v77_2

theorem entry77_2601 : proved 2601 2900 sheet77 := by
  change skewCheck 2601 2900 8500000 8 ⟨55, 75, 22, 22, 8, 2, 118⟩ = true
  exact skewCheck_of_vals hTS_v77 hTR_v77 hPK_z77 hPK_v77 (by decide +kernel)

def sheet93 : Device := ⟨⟨46, 63, 17, 17, 6, 11, 264⟩, 286, 0⟩

private def cML_z93 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_z93 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem hMF_z93 : cFastB 17 17 6 80 17 17 = 84 := by decide +kernel
private theorem hsB_z93 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem hML_z93 : buildCMid 17 17 6 80 (nmin (63 + 1) 17) 0 = cML_z93 := by decide +kernel
private theorem hRL_z93 : buildRInf 0 84 200 1 = rIL_z93 := by decide +kernel
private theorem hPK_z93_0 : pluckerChunk 63 17 17 6 80 0 9 cML_z93 rIL_z93 84 40 57 0 0 = (115590, 927233) := by decide +kernel
private theorem hPK_z93_1 : pluckerChunk 63 17 17 6 80 0 9 cML_z93 rIL_z93 84 40 17 115590 927233 = (165630, 2575525) := by decide +kernel
private theorem hPK_z93_2 : pluckerChunk 63 17 17 6 80 0 9 cML_z93 rIL_z93 84 17 0 165630 2575525 = (165630, 2575525) := by decide +kernel
private theorem hPK_z93 : pluckerUGFast 63 17 17 6 80 0 = (165630, 2575525) := by
  apply pluckerUGFast_of_chunk hMF_z93 hsB_z93 hML_z93 hRL_z93
  rw [show 17 + 80 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_z93_0]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_z93_1]
  exact hPK_z93_2
private def cML_v93 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_v93 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75]
private theorem hMF_v93 : cFastB 17 17 6 80 17 17 = 84 := by decide +kernel
private theorem hsB_v93 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem hML_v93 : buildCMid 17 17 6 80 (nmin (63 + 1) 17) 0 = cML_v93 := by decide +kernel
private theorem hRL_v93 : buildRInf 11 84 200 1 = rIL_v93 := by decide +kernel
private theorem hTS_v93 : triStatsFast 63 17 17 6 = (4662, 165998, 49168) := by decide +kernel
private theorem hTR_v93_0 : triRankChunk 46 17 17 6 64 0 0 = 64456 := by decide +kernel
private theorem hTR_v93 : triRankFastB 46 63 17 17 6 = 64456 := by
  apply triRankFastB_of_chunk
  exact hTR_v93_0
private theorem hPK_v93_0 : pluckerChunk 63 17 17 6 80 11 9 cML_v93 rIL_v93 84 40 57 0 0 = (82307, 1702965) := by decide +kernel
private theorem hPK_v93_1 : pluckerChunk 63 17 17 6 80 11 9 cML_v93 rIL_v93 84 40 17 82307 1702965 = (97804, 2376917) := by decide +kernel
private theorem hPK_v93_2 : pluckerChunk 63 17 17 6 80 11 9 cML_v93 rIL_v93 84 17 0 97804 2376917 = (97804, 2376917) := by decide +kernel
private theorem hPK_v93 : pluckerUGFast 63 17 17 6 80 11 = (97804, 2376917) := by
  apply pluckerUGFast_of_chunk hMF_v93 hsB_v93 hML_v93 hRL_v93
  rw [show 17 + 80 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_v93_0]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_v93_1]
  exact hPK_v93_2

theorem entry93_3201 : proved 3201 3349 sheet93 := by
  change skewCheck 3201 3349 286 0 ⟨46, 63, 17, 17, 6, 11, 264⟩ = true
  exact skewCheck_of_vals hTS_v93 hTR_v93 hPK_z93 hPK_v93 (by decide +kernel)

def sheet109 : Device := ⟨⟨38, 52, 15, 15, 5, 1, 83⟩, 85, 0⟩

private def cML_z109 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_z109 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem hMF_z109 : cFastB 15 15 5 67 15 15 = 66 := by decide +kernel
private theorem hsB_z109 : Nat.sqrt 66 = 8 := by decide +kernel
private theorem hML_z109 : buildCMid 15 15 5 67 (nmin (52 + 1) 15) 0 = cML_z109 := by decide +kernel
private theorem hRL_z109 : buildRInf 0 66 200 1 = rIL_z109 := by decide +kernel
private theorem hPK_z109_0 : pluckerChunk 52 15 15 5 67 0 8 cML_z109 rIL_z109 66 40 42 0 0 = (72367, 621714) := by decide +kernel
private theorem hPK_z109_1 : pluckerChunk 52 15 15 5 67 0 8 cML_z109 rIL_z109 66 40 2 72367 621714 = (88615, 1129891) := by decide +kernel
private theorem hPK_z109_2 : pluckerChunk 52 15 15 5 67 0 8 cML_z109 rIL_z109 66 2 0 88615 1129891 = (88615, 1129891) := by decide +kernel
private theorem hPK_z109 : pluckerUGFast 52 15 15 5 67 0 = (88615, 1129891) := by
  apply pluckerUGFast_of_chunk hMF_z109 hsB_z109 hML_z109 hRL_z109
  rw [show 15 + 67 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_z109_0]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_z109_1]
  exact hPK_z109_2
private def cML_v109 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_v109 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_v109 : cFastB 15 15 5 67 15 15 = 66 := by decide +kernel
private theorem hsB_v109 : Nat.sqrt 66 = 8 := by decide +kernel
private theorem hML_v109 : buildCMid 15 15 5 67 (nmin (52 + 1) 15) 0 = cML_v109 := by decide +kernel
private theorem hRL_v109 : buildRInf 1 66 200 1 = rIL_v109 := by decide +kernel
private theorem hTS_v109 : triStatsFast 52 15 15 5 = (3003, 88913, 27585) := by decide +kernel
private theorem hTR_v109_0 : triRankChunk 38 15 15 5 53 0 0 = 34116 := by decide +kernel
private theorem hTR_v109 : triRankFastB 38 52 15 15 5 = 34116 := by
  apply triRankFastB_of_chunk
  exact hTR_v109_0
private theorem hPK_v109_0 : pluckerChunk 52 15 15 5 67 1 8 cML_v109 rIL_v109 66 40 42 0 0 = (68607, 698251) := by decide +kernel
private theorem hPK_v109_1 : pluckerChunk 52 15 15 5 67 1 8 cML_v109 rIL_v109 66 40 2 68607 698251 = (81557, 1124599) := by decide +kernel
private theorem hPK_v109_2 : pluckerChunk 52 15 15 5 67 1 8 cML_v109 rIL_v109 66 2 0 81557 1124599 = (81557, 1124599) := by decide +kernel
private theorem hPK_v109 : pluckerUGFast 52 15 15 5 67 1 = (81557, 1124599) := by
  apply pluckerUGFast_of_chunk hMF_v109 hsB_v109 hML_v109 hRL_v109
  rw [show 15 + 67 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_v109_0]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_v109_1]
  exact hPK_v109_2

theorem entry109_3001 : proved 3001 3349 sheet109 := by
  change skewCheck 3001 3349 85 0 ⟨38, 52, 15, 15, 5, 1, 83⟩ = true
  exact skewCheck_of_vals hTS_v109 hTR_v109 hPK_z109 hPK_v109 (by decide +kernel)


end Koala7039.Projection.Cases
