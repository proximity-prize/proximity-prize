import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet6 : Device := ⟨⟨119, 163, 47, 47, 20, 27, 428⟩, 25000000, 20⟩

private def cML_z6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_z6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560]
private theorem hMF_z6 : cFastB 47 47 20 210 47 47 = 588 := by decide +kernel
private theorem hsB_z6 : Nat.sqrt 588 = 24 := by decide +kernel
private theorem hML_z6 : buildCMid 47 47 20 210 (nmin (163 + 1) 47) 0 = cML_z6 := by decide +kernel
private theorem hRL_z6 : buildRInf 20 588 200 1 = rIL_z6 := by decide +kernel
private theorem hPK_z6_0 : pluckerChunk 163 47 47 20 210 20 24 cML_z6 rIL_z6 588 40 217 0 0 = (746501, 17935181) := by decide +kernel
private theorem hPK_z6_1 : pluckerChunk 163 47 47 20 210 20 24 cML_z6 rIL_z6 588 40 177 746501 17935181 = (3065993, 107842712) := by decide +kernel
private theorem hPK_z6_2 : pluckerChunk 163 47 47 20 210 20 24 cML_z6 rIL_z6 588 40 137 3065993 107842712 = (4519473, 219758992) := by decide +kernel
private theorem hPK_z6_3 : pluckerChunk 163 47 47 20 210 20 24 cML_z6 rIL_z6 588 40 97 4519473 219758992 = (5037373, 278809862) := by decide +kernel
private theorem hPK_z6_4 : pluckerChunk 163 47 47 20 210 20 24 cML_z6 rIL_z6 588 40 57 5037373 278809862 = (5046496, 280153373) := by decide +kernel
private theorem hPK_z6_5 : pluckerChunk 163 47 47 20 210 20 24 cML_z6 rIL_z6 588 40 17 5046496 280153373 = (5046496, 280153373) := by decide +kernel
private theorem hPK_z6_6 : pluckerChunk 163 47 47 20 210 20 24 cML_z6 rIL_z6 588 17 0 5046496 280153373 = (5046496, 280153373) := by decide +kernel
private theorem hPK_z6 : pluckerUGFast 163 47 47 20 210 20 = (5046496, 280153373) := by
  apply pluckerUGFast_of_chunk hMF_z6 hsB_z6 hML_z6 hRL_z6
  rw [show 47 + 210 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_0]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_1]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_2]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_3]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_4]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_5]
  exact hPK_z6_6
private def cML_v6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_v6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547]
private theorem hMF_v6 : cFastB 47 47 20 210 47 47 = 588 := by decide +kernel
private theorem hsB_v6 : Nat.sqrt 588 = 24 := by decide +kernel
private theorem hML_v6 : buildCMid 47 47 20 210 (nmin (163 + 1) 47) 0 = cML_v6 := by decide +kernel
private theorem hRL_v6 : buildRInf 27 588 200 1 = rIL_v6 := by decide +kernel
private theorem hTS_v6 : triStatsFast 163 47 47 20 = (82614, 7673792, 2491272) := by decide +kernel
private theorem hTR_v6_0 : triRankChunk 119 47 47 20 80 84 0 = 516795 := by decide +kernel
private theorem hTR_v6_1 : triRankChunk 119 47 47 20 80 4 516795 = 2883859 := by decide +kernel
private theorem hTR_v6_2 : triRankChunk 119 47 47 20 4 0 2883859 = 2886194 := by decide +kernel
private theorem hTR_v6 : triRankFastB 119 163 47 47 20 = 2886194 := by
  apply triRankFastB_of_chunk
  rw [show 163 + 1 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_0]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_1]
  exact hTR_v6_2
private theorem hPK_v6_0 : pluckerChunk 163 47 47 20 210 27 24 cML_v6 rIL_v6 588 40 217 0 0 = (704851, 21870665) := by decide +kernel
private theorem hPK_v6_1 : pluckerChunk 163 47 47 20 210 27 24 cML_v6 rIL_v6 588 40 177 704851 21870665 = (2861234, 120648836) := by decide +kernel
private theorem hPK_v6_2 : pluckerChunk 163 47 47 20 210 27 24 cML_v6 rIL_v6 588 40 137 2861234 120648836 = (4146714, 228550476) := by decide +kernel
private theorem hPK_v6_3 : pluckerChunk 163 47 47 20 210 27 24 cML_v6 rIL_v6 588 40 97 4146714 228550476 = (4512130, 272289268) := by decide +kernel
private theorem hPK_v6_4 : pluckerChunk 163 47 47 20 210 27 24 cML_v6 rIL_v6 588 40 57 4512130 272289268 = (4512534, 272352440) := by decide +kernel
private theorem hPK_v6_5 : pluckerChunk 163 47 47 20 210 27 24 cML_v6 rIL_v6 588 40 17 4512534 272352440 = (4512534, 272352440) := by decide +kernel
private theorem hPK_v6_6 : pluckerChunk 163 47 47 20 210 27 24 cML_v6 rIL_v6 588 17 0 4512534 272352440 = (4512534, 272352440) := by decide +kernel
private theorem hPK_v6 : pluckerUGFast 163 47 47 20 210 27 = (4512534, 272352440) := by
  apply pluckerUGFast_of_chunk hMF_v6 hsB_v6 hML_v6 hRL_v6
  rw [show 47 + 210 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_0]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_1]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_2]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_3]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_4]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_5]
  exact hPK_v6_6

theorem entry6_2031 : proved 2031 2340 sheet6 := by
  change skewCheck 2031 2340 25000000 20 ⟨119, 163, 47, 47, 20, 27, 428⟩ = true
  exact skewCheck_of_vals hTS_v6 hTR_v6 hPK_z6 hPK_v6 (by decide +kernel)

def sheet34 : Device := ⟨⟨83, 113, 33, 33, 12, 10, 175⟩, 8500000, 12⟩

private def cML_z34 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 220, 231, 241, 250, 258, 265, 271, 276, 280, 283, 285]
private def rIL_z34 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272]
private theorem hMF_z34 : cFastB 33 33 12 146 33 33 = 286 := by decide +kernel
private theorem hsB_z34 : Nat.sqrt 286 = 16 := by decide +kernel
private theorem hML_z34 : buildCMid 33 33 12 146 (nmin (113 + 1) 33) 0 = cML_z34 := by decide +kernel
private theorem hRL_z34 : buildRInf 12 286 200 1 = rIL_z34 := by decide +kernel
private theorem hPK_z34_0 : pluckerChunk 113 33 33 12 146 12 16 cML_z34 rIL_z34 286 40 139 0 0 = (447145, 7639614) := by decide +kernel
private theorem hPK_z34_1 : pluckerChunk 113 33 33 12 146 12 16 cML_z34 rIL_z34 286 40 99 447145 7639614 = (1067865, 33128714) := by decide +kernel
private theorem hPK_z34_2 : pluckerChunk 113 33 33 12 146 12 16 cML_z34 rIL_z34 286 40 59 1067865 33128714 = (1239060, 46130185) := by decide +kernel
private theorem hPK_z34_3 : pluckerChunk 113 33 33 12 146 12 16 cML_z34 rIL_z34 286 40 19 1239060 46130185 = (1239074, 46131740) := by decide +kernel
private theorem hPK_z34_4 : pluckerChunk 113 33 33 12 146 12 16 cML_z34 rIL_z34 286 19 0 1239074 46131740 = (1239074, 46131740) := by decide +kernel
private theorem hPK_z34 : pluckerUGFast 113 33 33 12 146 12 = (1239074, 46131740) := by
  apply pluckerUGFast_of_chunk hMF_z34 hsB_z34 hML_z34 hRL_z34
  rw [show 33 + 146 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_z34_0]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_z34_1]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_z34_2]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_z34_3]
  exact hPK_z34_4
private def cML_v34 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 220, 231, 241, 250, 258, 265, 271, 276, 280, 283, 285]
private def rIL_v34 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276]
private theorem hMF_v34 : cFastB 33 33 12 146 33 33 = 286 := by decide +kernel
private theorem hsB_v34 : Nat.sqrt 286 = 16 := by decide +kernel
private theorem hML_v34 : buildCMid 33 33 12 146 (nmin (113 + 1) 33) 0 = cML_v34 := by decide +kernel
private theorem hRL_v34 : buildRInf 10 286 200 1 = rIL_v34 := by decide +kernel
private theorem hTS_v34 : triStatsFast 113 33 33 12 = (27885, 1797796, 576407) := by decide +kernel
private theorem hTR_v34_0 : triRankChunk 83 33 33 12 80 34 0 = 387019 := by decide +kernel
private theorem hTR_v34_1 : triRankChunk 83 33 33 12 34 0 387019 = 686318 := by decide +kernel
private theorem hTR_v34 : triRankFastB 83 113 33 33 12 = 686318 := by
  apply triRankFastB_of_chunk
  rw [show 113 + 1 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_v34_0]
  exact hTR_v34_1
private theorem hPK_v34_0 : pluckerChunk 113 33 33 12 146 10 16 cML_v34 rIL_v34 286 40 139 0 0 = (458171, 6889238) := by decide +kernel
private theorem hPK_v34_1 : pluckerChunk 113 33 33 12 146 10 16 cML_v34 rIL_v34 286 40 99 458171 6889238 = (1105396, 32009090) := by decide +kernel
private theorem hPK_v34_2 : pluckerChunk 113 33 33 12 146 10 16 cML_v34 rIL_v34 286 40 59 1105396 32009090 = (1300186, 46472342) := by decide +kernel
private theorem hPK_v34_3 : pluckerChunk 113 33 33 12 146 10 16 cML_v34 rIL_v34 286 40 19 1300186 46472342 = (1300492, 46505158) := by decide +kernel
private theorem hPK_v34_4 : pluckerChunk 113 33 33 12 146 10 16 cML_v34 rIL_v34 286 19 0 1300492 46505158 = (1300492, 46505158) := by decide +kernel
private theorem hPK_v34 : pluckerUGFast 113 33 33 12 146 10 = (1300492, 46505158) := by
  apply pluckerUGFast_of_chunk hMF_v34 hsB_v34 hML_v34 hRL_v34
  rw [show 33 + 146 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_v34_0]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_v34_1]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_v34_2]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_v34_3]
  exact hPK_v34_4

theorem entry34_2601 : proved 2601 2750 sheet34 := by
  change skewCheck 2601 2750 8500000 12 ⟨83, 113, 33, 33, 12, 10, 175⟩ = true
  exact skewCheck_of_vals hTS_v34 hTR_v34 hPK_z34 hPK_v34 (by decide +kernel)

def sheet62 : Device := ⟨⟨75, 102, 32, 32, 15, 10, 87⟩, 179, 2⟩

private def cML_z62 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 183, 197, 210, 222, 233, 243, 252, 260, 267, 273, 278, 282, 285, 287]
private def rIL_z62 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280]
private theorem hMF_z62 : cFastB 32 32 15 134 32 32 = 288 := by decide +kernel
private theorem hsB_z62 : Nat.sqrt 288 = 16 := by decide +kernel
private theorem hML_z62 : buildCMid 32 32 15 134 (nmin (102 + 1) 32) 0 = cML_z62 := by decide +kernel
private theorem hRL_z62 : buildRInf 2 288 200 1 = rIL_z62 := by decide +kernel
private theorem hPK_z62_0 : pluckerChunk 102 32 32 15 134 2 16 cML_z62 rIL_z62 288 40 126 0 0 = (450917, 2953852) := by decide +kernel
private theorem hPK_z62_1 : pluckerChunk 102 32 32 15 134 2 16 cML_z62 rIL_z62 288 40 86 450917 2953852 = (1122497, 20767656) := by decide +kernel
private theorem hPK_z62_2 : pluckerChunk 102 32 32 15 134 2 16 cML_z62 rIL_z62 288 40 46 1122497 20767656 = (1342701, 34354024) := by decide +kernel
private theorem hPK_z62_3 : pluckerChunk 102 32 32 15 134 2 16 cML_z62 rIL_z62 288 40 6 1342701 34354024 = (1344971, 34561954) := by decide +kernel
private theorem hPK_z62_4 : pluckerChunk 102 32 32 15 134 2 16 cML_z62 rIL_z62 288 6 0 1344971 34561954 = (1344971, 34561954) := by decide +kernel
private theorem hPK_z62 : pluckerUGFast 102 32 32 15 134 2 = (1344971, 34561954) := by
  apply pluckerUGFast_of_chunk hMF_z62 hsB_z62 hML_z62 hRL_z62
  rw [show 32 + 134 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_z62_0]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_z62_1]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_z62_2]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_z62_3]
  exact hPK_z62_4
private def cML_v62 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 183, 197, 210, 222, 233, 243, 252, 260, 267, 273, 278, 282, 285, 287]
private def rIL_v62 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276]
private theorem hMF_v62 : cFastB 32 32 15 134 32 32 = 288 := by decide +kernel
private theorem hsB_v62 : Nat.sqrt 288 = 16 := by decide +kernel
private theorem hML_v62 : buildCMid 32 32 15 134 (nmin (102 + 1) 32) 0 = cML_v62 := by decide +kernel
private theorem hRL_v62 : buildRInf 10 288 200 1 = rIL_v62 := by decide +kernel
private theorem hTS_v62 : triStatsFast 102 32 32 15 = (25056, 1471368, 515784) := by decide +kernel
private theorem hTR_v62_0 : triRankChunk 75 32 32 15 80 23 0 = 423137 := by decide +kernel
private theorem hTR_v62_1 : triRankChunk 75 32 32 15 23 0 423137 = 551219 := by decide +kernel
private theorem hTR_v62 : triRankFastB 75 102 32 32 15 = 551219 := by
  apply triRankFastB_of_chunk
  rw [show 102 + 1 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_v62_0]
  exact hTR_v62_1
private theorem hPK_v62_0 : pluckerChunk 102 32 32 15 134 10 16 cML_v62 rIL_v62 288 40 126 0 0 = (404347, 6092173) := by decide +kernel
private theorem hPK_v62_1 : pluckerChunk 102 32 32 15 134 10 16 cML_v62 rIL_v62 288 40 86 404347 6092173 = (930022, 26425385) := by decide +kernel
private theorem hPK_v62_2 : pluckerChunk 102 32 32 15 134 10 16 cML_v62 rIL_v62 288 40 46 930022 26425385 = (1028472, 33449349) := by decide +kernel
private theorem hPK_v62_3 : pluckerChunk 102 32 32 15 134 10 16 cML_v62 rIL_v62 288 40 6 1028472 33449349 = (1028472, 33449349) := by decide +kernel
private theorem hPK_v62_4 : pluckerChunk 102 32 32 15 134 10 16 cML_v62 rIL_v62 288 6 0 1028472 33449349 = (1028472, 33449349) := by decide +kernel
private theorem hPK_v62 : pluckerUGFast 102 32 32 15 134 10 = (1028472, 33449349) := by
  apply pluckerUGFast_of_chunk hMF_v62 hsB_v62 hML_v62 hRL_v62
  rw [show 32 + 134 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_v62_0]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_v62_1]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_v62_2]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_v62_3]
  exact hPK_v62_4

theorem entry62_2901 : proved 2901 3200 sheet62 := by
  change skewCheck 2901 3200 179 2 ⟨75, 102, 32, 32, 15, 10, 87⟩ = true
  exact skewCheck_of_vals hTS_v62 hTR_v62 hPK_z62 hPK_v62 (by decide +kernel)

def sheet90 : Device := ⟨⟨64, 88, 25, 25, 8, 5, 118⟩, 8500000, 8⟩

private def cML_z90 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 126, 134, 141, 147, 152, 156, 159, 161]
private def rIL_z90 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148]
private theorem hMF_z90 : cFastB 25 25 8 113 25 25 = 162 := by decide +kernel
private theorem hsB_z90 : Nat.sqrt 162 = 12 := by decide +kernel
private theorem hML_z90 : buildCMid 25 25 8 113 (nmin (88 + 1) 25) 0 = cML_z90 := by decide +kernel
private theorem hRL_z90 : buildRInf 8 162 200 1 = rIL_z90 := by decide +kernel
private theorem hPK_z90_0 : pluckerChunk 88 25 25 8 113 8 12 cML_z90 rIL_z90 162 40 98 0 0 = (243490, 3763163) := by decide +kernel
private theorem hPK_z90_1 : pluckerChunk 88 25 25 8 113 8 12 cML_z90 rIL_z90 162 40 58 243490 3763163 = (438490, 12011142) := by decide +kernel
private theorem hPK_z90_2 : pluckerChunk 88 25 25 8 113 8 12 cML_z90 rIL_z90 162 40 18 438490 12011142 = (447884, 12688439) := by decide +kernel
private theorem hPK_z90_3 : pluckerChunk 88 25 25 8 113 8 12 cML_z90 rIL_z90 162 18 0 447884 12688439 = (447884, 12688439) := by decide +kernel
private theorem hPK_z90 : pluckerUGFast 88 25 25 8 113 8 = (447884, 12688439) := by
  apply pluckerUGFast_of_chunk hMF_z90 hsB_z90 hML_z90 hRL_z90
  rw [show 25 + 113 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_z90_0]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_z90_1]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_z90_2]
  exact hPK_z90_3
private def cML_v90 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 126, 134, 141, 147, 152, 156, 159, 161]
private def rIL_v90 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151]
private theorem hMF_v90 : cFastB 25 25 8 113 25 25 = 162 := by decide +kernel
private theorem hsB_v90 : Nat.sqrt 162 = 12 := by decide +kernel
private theorem hML_v90 : buildCMid 25 25 8 113 (nmin (88 + 1) 25) 0 = cML_v90 := by decide +kernel
private theorem hRL_v90 : buildRInf 5 162 200 1 = rIL_v90 := by decide +kernel
private theorem hTS_v90 : triStatsFast 88 25 25 8 = (12393, 620028, 189864) := by decide +kernel
private theorem hTR_v90_0 : triRankChunk 64 25 25 8 80 9 0 = 224655 := by decide +kernel
private theorem hTR_v90_1 : triRankChunk 64 25 25 8 9 0 224655 = 234225 := by decide +kernel
private theorem hTR_v90 : triRankFastB 64 88 25 25 8 = 234225 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_v90_0]
  exact hTR_v90_1
private theorem hPK_v90_0 : pluckerChunk 88 25 25 8 113 5 12 cML_v90 rIL_v90 162 40 98 0 0 = (256825, 3115357) := by decide +kernel
private theorem hPK_v90_1 : pluckerChunk 88 25 25 8 113 5 12 cML_v90 rIL_v90 162 40 58 256825 3115357 = (477065, 11659697) := by decide +kernel
private theorem hPK_v90_2 : pluckerChunk 88 25 25 8 113 5 12 cML_v90 rIL_v90 162 40 18 477065 11659697 = (494490, 12859838) := by decide +kernel
private theorem hPK_v90_3 : pluckerChunk 88 25 25 8 113 5 12 cML_v90 rIL_v90 162 18 0 494490 12859838 = (494490, 12859838) := by decide +kernel
private theorem hPK_v90 : pluckerUGFast 88 25 25 8 113 5 = (494490, 12859838) := by
  apply pluckerUGFast_of_chunk hMF_v90 hsB_v90 hML_v90 hRL_v90
  rw [show 25 + 113 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_v90_0]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_v90_1]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_v90_2]
  exact hPK_v90_3

theorem entry90_3201 : proved 3201 3429 sheet90 := by
  change skewCheck 3201 3429 8500000 8 ⟨64, 88, 25, 25, 8, 5, 118⟩ = true
  exact skewCheck_of_vals hTS_v90 hTR_v90 hPK_z90 hPK_v90 (by decide +kernel)

def sheet118 : Device := ⟨⟨56, 77, 22, 22, 9, 15, 159⟩, 319, 0⟩

private def cML_z118 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_z118 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132]
private theorem hMF_z118 : cFastB 22 22 9 99 22 22 = 140 := by decide +kernel
private theorem hsB_z118 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem hML_z118 : buildCMid 22 22 9 99 (nmin (77 + 1) 22) 0 = cML_z118 := by decide +kernel
private theorem hRL_z118 : buildRInf 0 140 200 1 = rIL_z118 := by decide +kernel
private theorem hPK_z118_0 : pluckerChunk 77 22 22 9 99 0 11 cML_z118 rIL_z118 140 40 81 0 0 = (220837, 1377794) := by decide +kernel
private theorem hPK_z118_1 : pluckerChunk 77 22 22 9 99 0 11 cML_z118 rIL_z118 140 40 41 220837 1377794 = (398910, 6881711) := by decide +kernel
private theorem hPK_z118_2 : pluckerChunk 77 22 22 9 99 0 11 cML_z118 rIL_z118 140 40 1 398910 6881711 = (410810, 7596788) := by decide +kernel
private theorem hPK_z118_3 : pluckerChunk 77 22 22 9 99 0 11 cML_z118 rIL_z118 140 1 0 410810 7596788 = (410810, 7596788) := by decide +kernel
private theorem hPK_z118 : pluckerUGFast 77 22 22 9 99 0 = (410810, 7596788) := by
  apply pluckerUGFast_of_chunk hMF_z118 hsB_z118 hML_z118 hRL_z118
  rw [show 22 + 99 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_z118_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_z118_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_z118_2]
  exact hPK_z118_3
private def cML_v118 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_v118 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127]
private theorem hMF_v118 : cFastB 22 22 9 99 22 22 = 140 := by decide +kernel
private theorem hsB_v118 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem hML_v118 : buildCMid 22 22 9 99 (nmin (77 + 1) 22) 0 = cML_v118 := by decide +kernel
private theorem hRL_v118 : buildRInf 15 140 200 1 = rIL_v118 := by decide +kernel
private theorem hTS_v118 : triStatsFast 77 22 22 9 = (9380, 411005, 130905) := by decide +kernel
private theorem hTR_v118_0 : triRankChunk 56 22 22 9 78 0 0 = 154960 := by decide +kernel
private theorem hTR_v118 : triRankFastB 56 77 22 22 9 = 154960 := by
  apply triRankFastB_of_chunk
  exact hTR_v118_0
private theorem hPK_v118_0 : pluckerChunk 77 22 22 9 99 15 11 cML_v118 rIL_v118 140 40 81 0 0 = (157705, 3660799) := by decide +kernel
private theorem hPK_v118_1 : pluckerChunk 77 22 22 9 99 15 11 cML_v118 rIL_v118 140 40 41 157705 3660799 = (226130, 6870891) := by decide +kernel
private theorem hPK_v118_2 : pluckerChunk 77 22 22 9 99 15 11 cML_v118 rIL_v118 140 40 1 226130 6870891 = (226130, 6870891) := by decide +kernel
private theorem hPK_v118_3 : pluckerChunk 77 22 22 9 99 15 11 cML_v118 rIL_v118 140 1 0 226130 6870891 = (226130, 6870891) := by decide +kernel
private theorem hPK_v118 : pluckerUGFast 77 22 22 9 99 15 = (226130, 6870891) := by
  apply pluckerUGFast_of_chunk hMF_v118 hsB_v118 hML_v118 hRL_v118
  rw [show 22 + 99 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_v118_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_v118_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_v118_2]
  exact hPK_v118_3

theorem entry118_2901 : proved 2901 3200 sheet118 := by
  change skewCheck 2901 3200 319 0 ⟨56, 77, 22, 22, 9, 15, 159⟩ = true
  exact skewCheck_of_vals hTS_v118 hTR_v118 hPK_z118 hPK_v118 (by decide +kernel)

def sheet146 : Device := ⟨⟨47, 65, 17, 17, 5, 1, 113⟩, 8500000, 5⟩

private def cML_z146 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 68, 72, 75, 77]
private def rIL_z146 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem hMF_z146 : cFastB 17 17 5 82 17 17 = 78 := by decide +kernel
private theorem hsB_z146 : Nat.sqrt 78 = 8 := by decide +kernel
private theorem hML_z146 : buildCMid 17 17 5 82 (nmin (65 + 1) 17) 0 = cML_z146 := by decide +kernel
private theorem hRL_z146 : buildRInf 5 78 200 1 = rIL_z146 := by decide +kernel
private theorem hPK_z146_0 : pluckerChunk 65 17 17 5 82 5 8 cML_z146 rIL_z146 78 40 59 0 0 = (95752, 1434193) := by decide +kernel
private theorem hPK_z146_1 : pluckerChunk 65 17 17 5 82 5 8 cML_z146 rIL_z146 78 40 19 95752 1434193 = (124594, 2587152) := by decide +kernel
private theorem hPK_z146_2 : pluckerChunk 65 17 17 5 82 5 8 cML_z146 rIL_z146 78 19 0 124594 2587152 = (124594, 2587152) := by decide +kernel
private theorem hPK_z146 : pluckerUGFast 65 17 17 5 82 5 = (124594, 2587152) := by
  apply pluckerUGFast_of_chunk hMF_z146 hsB_z146 hML_z146 hRL_z146
  rw [show 17 + 82 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_z146_0]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_z146_1]
  exact hPK_z146_2
private def cML_v146 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 68, 72, 75, 77]
private def rIL_v146 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_v146 : cFastB 17 17 5 82 17 17 = 78 := by decide +kernel
private theorem hsB_v146 : Nat.sqrt 78 = 8 := by decide +kernel
private theorem hML_v146 : buildCMid 17 17 5 82 (nmin (65 + 1) 17) 0 = cML_v146 := by decide +kernel
private theorem hRL_v146 : buildRInf 1 78 200 1 = rIL_v146 := by decide +kernel
private theorem hTS_v146 : triStatsFast 65 17 17 5 = (4485, 164164, 46003) := by decide +kernel
private theorem hTR_v146_0 : triRankChunk 47 17 17 5 66 0 0 = 62958 := by decide +kernel
private theorem hTR_v146 : triRankFastB 47 65 17 17 5 = 62958 := by
  apply triRankFastB_of_chunk
  exact hTR_v146_0
private theorem hPK_v146_0 : pluckerChunk 65 17 17 5 82 1 8 cML_v146 rIL_v146 78 40 59 0 0 = (108305, 1073263) := by decide +kernel
private theorem hPK_v146_1 : pluckerChunk 65 17 17 5 82 1 8 cML_v146 rIL_v146 78 40 19 108305 1073263 = (152341, 2640486) := by decide +kernel
private theorem hPK_v146_2 : pluckerChunk 65 17 17 5 82 1 8 cML_v146 rIL_v146 78 19 0 152341 2640486 = (152341, 2640486) := by decide +kernel
private theorem hPK_v146 : pluckerUGFast 65 17 17 5 82 1 = (152341, 2640486) := by
  apply pluckerUGFast_of_chunk hMF_v146 hsB_v146 hML_v146 hRL_v146
  rw [show 17 + 82 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_v146_0]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_v146_1]
  exact hPK_v146_2

theorem entry146_3201 : proved 3201 3429 sheet146 := by
  change skewCheck 3201 3429 8500000 5 ⟨47, 65, 17, 17, 5, 1, 113⟩ = true
  exact skewCheck_of_vals hTS_v146 hTR_v146 hPK_z146 hPK_v146 (by decide +kernel)

def sheet174 : Device := ⟨⟨40, 55, 15, 15, 5, 2, 97⟩, 319, 0⟩

private def cML_z174 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_z174 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem hMF_z174 : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem hsB_z174 : Nat.sqrt 66 = 8 := by decide +kernel
private theorem hML_z174 : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_z174 := by decide +kernel
private theorem hRL_z174 : buildRInf 0 66 200 1 = rIL_z174 := by decide +kernel
private theorem hPK_z174_0 : pluckerChunk 55 15 15 5 70 0 8 cML_z174 rIL_z174 66 40 45 0 0 = (78412, 682218) := by decide +kernel
private theorem hPK_z174_1 : pluckerChunk 55 15 15 5 70 0 8 cML_z174 rIL_z174 66 40 5 78412 682218 = (99286, 1355110) := by decide +kernel
private theorem hPK_z174_2 : pluckerChunk 55 15 15 5 70 0 8 cML_z174 rIL_z174 66 5 0 99286 1355110 = (99286, 1355110) := by decide +kernel
private theorem hPK_z174 : pluckerUGFast 55 15 15 5 70 0 = (99286, 1355110) := by
  apply pluckerUGFast_of_chunk hMF_z174 hsB_z174 hML_z174 hRL_z174
  rw [show 15 + 70 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_z174_0]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_z174_1]
  exact hPK_z174_2
private def cML_v174 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_v174 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63]
private theorem hMF_v174 : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem hsB_v174 : Nat.sqrt 66 = 8 := by decide +kernel
private theorem hML_v174 : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_v174 := by decide +kernel
private theorem hRL_v174 : buildRInf 2 66 200 1 = rIL_v174 := by decide +kernel
private theorem hTS_v174 : triStatsFast 55 15 15 5 = (3201, 99605, 29460) := by decide +kernel
private theorem hTR_v174_0 : triRankChunk 40 15 15 5 56 0 0 = 38340 := by decide +kernel
private theorem hTR_v174 : triRankFastB 40 55 15 15 5 = 38340 := by
  apply triRankFastB_of_chunk
  exact hTR_v174_0
private theorem hPK_v174_0 : pluckerChunk 55 15 15 5 70 2 8 cML_v174 rIL_v174 66 40 45 0 0 = (71421, 837234) := by decide +kernel
private theorem hPK_v174_1 : pluckerChunk 55 15 15 5 70 2 8 cML_v174 rIL_v174 66 40 5 71421 837234 = (85737, 1341339) := by decide +kernel
private theorem hPK_v174_2 : pluckerChunk 55 15 15 5 70 2 8 cML_v174 rIL_v174 66 5 0 85737 1341339 = (85737, 1341339) := by decide +kernel
private theorem hPK_v174 : pluckerUGFast 55 15 15 5 70 2 = (85737, 1341339) := by
  apply pluckerUGFast_of_chunk hMF_v174 hsB_v174 hML_v174 hRL_v174
  rw [show 15 + 70 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_v174_0]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_v174_1]
  exact hPK_v174_2

theorem entry174_2751 : proved 2751 2900 sheet174 := by
  change skewCheck 2751 2900 319 0 ⟨40, 55, 15, 15, 5, 2, 97⟩ = true
  exact skewCheck_of_vals hTS_v174 hTR_v174 hPK_z174 hPK_v174 (by decide +kernel)

def sheet202 : Device := ⟨⟨35, 48, 14, 14, 6, 1, 95⟩, 119, 1⟩

private def cML_z202 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_z202 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_z202 : cFastB 14 14 6 62 14 14 = 63 := by decide +kernel
private theorem hsB_z202 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_z202 : buildCMid 14 14 6 62 (nmin (48 + 1) 14) 0 = cML_z202 := by decide +kernel
private theorem hRL_z202 : buildRInf 1 63 200 1 = rIL_z202 := by decide +kernel
private theorem hPK_z202_0 : pluckerChunk 48 14 14 6 62 1 7 cML_z202 rIL_z202 63 40 36 0 0 = (58538, 596779) := by decide +kernel
private theorem hPK_z202_1 : pluckerChunk 48 14 14 6 62 1 7 cML_z202 rIL_z202 63 36 0 58538 596779 = (66238, 844996) := by decide +kernel
private theorem hPK_z202 : pluckerUGFast 48 14 14 6 62 1 = (66238, 844996) := by
  apply pluckerUGFast_of_chunk hMF_z202 hsB_z202 hML_z202 hRL_z202
  rw [show 14 + 62 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_z202_0]
  exact hPK_z202_1
private def cML_v202 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_v202 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_v202 : cFastB 14 14 6 62 14 14 = 63 := by decide +kernel
private theorem hsB_v202 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_v202 : buildCMid 14 14 6 62 (nmin (48 + 1) 14) 0 = cML_v202 := by decide +kernel
private theorem hRL_v202 : buildRInf 1 63 200 1 = rIL_v202 := by decide +kernel
private theorem hTS_v202 : triStatsFast 48 14 14 6 = (2646, 72429, 23436) := by decide +kernel
private theorem hTR_v202_0 : triRankChunk 35 14 14 6 49 0 0 = 27566 := by decide +kernel
private theorem hTR_v202 : triRankFastB 35 48 14 14 6 = 27566 := by
  apply triRankFastB_of_chunk
  exact hTR_v202_0
private theorem hPK_v202_0 : pluckerChunk 48 14 14 6 62 1 7 cML_v202 rIL_v202 63 40 36 0 0 = (58538, 596779) := by decide +kernel
private theorem hPK_v202_1 : pluckerChunk 48 14 14 6 62 1 7 cML_v202 rIL_v202 63 36 0 58538 596779 = (66238, 844996) := by decide +kernel
private theorem hPK_v202 : pluckerUGFast 48 14 14 6 62 1 = (66238, 844996) := by
  apply pluckerUGFast_of_chunk hMF_v202 hsB_v202 hML_v202 hRL_v202
  rw [show 14 + 62 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_v202_0]
  exact hPK_v202_1

theorem entry202_3201 : proved 3201 3429 sheet202 := by
  change skewCheck 3201 3429 119 1 ⟨35, 48, 14, 14, 6, 1, 95⟩ = true
  exact skewCheck_of_vals hTS_v202 hTR_v202 hPK_z202 hPK_v202 (by decide +kernel)

def sheet230 : Device := ⟨⟨27, 37, 10, 10, 4, 0, 75⟩, 319, 0⟩

private def cML_z230 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 29, 32, 34]
private def rIL_z230 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem hMF_z230 : cFastB 10 10 4 47 10 10 = 35 := by decide +kernel
private theorem hsB_z230 : Nat.sqrt 35 = 5 := by decide +kernel
private theorem hML_z230 : buildCMid 10 10 4 47 (nmin (37 + 1) 10) 0 = cML_z230 := by decide +kernel
private theorem hRL_z230 : buildRInf 0 35 200 1 = rIL_z230 := by decide +kernel
private theorem hPK_z230_0 : pluckerChunk 37 10 10 4 47 0 5 cML_z230 rIL_z230 35 40 17 0 0 = (23754, 214613) := by decide +kernel
private theorem hPK_z230_1 : pluckerChunk 37 10 10 4 47 0 5 cML_z230 rIL_z230 35 17 0 23754 214613 = (24150, 226866) := by decide +kernel
private theorem hPK_z230 : pluckerUGFast 37 10 10 4 47 0 = (24150, 226866) := by
  apply pluckerUGFast_of_chunk hMF_z230 hsB_z230 hML_z230 hRL_z230
  rw [show 10 + 47 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_z230_0]
  exact hPK_z230_1
private def cML_v230 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 29, 32, 34]
private def rIL_v230 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem hMF_v230 : cFastB 10 10 4 47 10 10 = 35 := by decide +kernel
private theorem hsB_v230 : Nat.sqrt 35 = 5 := by decide +kernel
private theorem hML_v230 : buildCMid 10 10 4 47 (nmin (37 + 1) 10) 0 = cML_v230 := by decide +kernel
private theorem hRL_v230 : buildRInf 0 35 200 1 = rIL_v230 := by decide +kernel
private theorem hTS_v230 : triStatsFast 37 10 10 4 = (1155, 24150, 7215) := by decide +kernel
private theorem hTR_v230_0 : triRankChunk 27 10 10 4 38 0 0 = 9470 := by decide +kernel
private theorem hTR_v230 : triRankFastB 27 37 10 10 4 = 9470 := by
  apply triRankFastB_of_chunk
  exact hTR_v230_0
private theorem hPK_v230_0 : pluckerChunk 37 10 10 4 47 0 5 cML_v230 rIL_v230 35 40 17 0 0 = (23754, 214613) := by decide +kernel
private theorem hPK_v230_1 : pluckerChunk 37 10 10 4 47 0 5 cML_v230 rIL_v230 35 17 0 23754 214613 = (24150, 226866) := by decide +kernel
private theorem hPK_v230 : pluckerUGFast 37 10 10 4 47 0 = (24150, 226866) := by
  apply pluckerUGFast_of_chunk hMF_v230 hsB_v230 hML_v230 hRL_v230
  rw [show 10 + 47 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_v230_0]
  exact hPK_v230_1

theorem entry230_3201 : proved 3201 3429 sheet230 := by
  change skewCheck 3201 3429 319 0 ⟨27, 37, 10, 10, 4, 0, 75⟩ = true
  exact skewCheck_of_vals hTS_v230 hTR_v230 hPK_z230 hPK_v230 (by decide +kernel)


end Koala7039.Projection.Cases
