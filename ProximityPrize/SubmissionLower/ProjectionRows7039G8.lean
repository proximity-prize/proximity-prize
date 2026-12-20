import ProximityPrize.SubmissionLower.ProjectionRule7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 24000
namespace Koala7039.Projection
open Koala7000.MiddleBanks
def device8 : Device := ⟨⟨94, 128, 39, 39, 16, 5, 125⟩, 8500000, 16⟩

private def cML_z8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_z8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404]
private theorem hMF_z8 : cFastB 39 39 16 167 39 39 = 408 := by decide +kernel
private theorem hsB_z8 : Nat.sqrt 408 = 20 := by decide +kernel
private theorem hML_z8 : buildCMid 39 39 16 167 (nmin (128 + 1) 39) 0 = cML_z8 := by decide +kernel
private theorem hRL_z8 : buildRInf 16 408 200 1 = rIL_z8 := by decide +kernel
private theorem hPK_z8_0 : pluckerChunk 128 39 39 16 167 16 20 cML_z8 rIL_z8 408 40 166 0 0 = (558684, 11225950) := by decide +kernel
private theorem hPK_z8_1 : pluckerChunk 128 39 39 16 167 16 20 cML_z8 rIL_z8 408 40 126 558684 11225950 = (1663374, 55562389) := by decide +kernel
private theorem hPK_z8_2 : pluckerChunk 128 39 39 16 167 16 20 cML_z8 rIL_z8 408 40 86 1663374 55562389 = (2115550, 90703898) := by decide +kernel
private theorem hPK_z8_3 : pluckerChunk 128 39 39 16 167 16 20 cML_z8 rIL_z8 408 40 46 2115550 90703898 = (2133888, 92705141) := by decide +kernel
private theorem hPK_z8_4 : pluckerChunk 128 39 39 16 167 16 20 cML_z8 rIL_z8 408 40 6 2133888 92705141 = (2133888, 92705141) := by decide +kernel
private theorem hPK_z8_5 : pluckerChunk 128 39 39 16 167 16 20 cML_z8 rIL_z8 408 6 0 2133888 92705141 = (2133888, 92705141) := by decide +kernel
private theorem hPK_z8 : pluckerUGFast 128 39 39 16 167 16 = (2133888, 92705141) := by
  apply pluckerUGFast_of_chunk hMF_z8 hsB_z8 hML_z8 hRL_z8
  rw [show 39 + 167 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_0]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_1]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_2]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_3]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_4]
  exact hPK_z8_5
private def cML_v8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_v8 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396]
private theorem hMF_v8 : cFastB 39 39 16 167 39 39 = 408 := by decide +kernel
private theorem hsB_v8 : Nat.sqrt 408 = 20 := by decide +kernel
private theorem hML_v8 : buildCMid 39 39 16 167 (nmin (128 + 1) 39) 0 = cML_v8 := by decide +kernel
private theorem hRL_v8 : buildRInf 5 408 200 1 = rIL_v8 := by decide +kernel
private theorem hTS_v8 : triStatsFast 128 39 39 16 = (44676, 3280184, 1109896) := by decide +kernel
private theorem hTR_v8_0 : triRankChunk 94 39 39 16 80 49 0 = 493591 := by decide +kernel
private theorem hTR_v8_1 : triRankChunk 94 39 39 16 49 0 493591 = 1233431 := by decide +kernel
private theorem hTR_v8 : triRankFastB 94 128 39 39 16 = 1233431 := by
  apply triRankFastB_of_chunk
  rw [show 128 + 1 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_v8_0]
  exact hTR_v8_1
private theorem hPK_v8_0 : pluckerChunk 128 39 39 16 167 5 20 cML_v8 rIL_v8 408 40 166 0 0 = (623767, 5666960) := by decide +kernel
private theorem hPK_v8_1 : pluckerChunk 128 39 39 16 167 5 20 cML_v8 rIL_v8 408 40 126 623767 5666960 = (1959915, 40811059) := by decide +kernel
private theorem hPK_v8_2 : pluckerChunk 128 39 39 16 167 5 20 cML_v8 rIL_v8 408 40 86 1959915 40811059 = (2653715, 85165339) := by decide +kernel
private theorem hPK_v8_3 : pluckerChunk 128 39 39 16 167 5 20 cML_v8 rIL_v8 408 40 46 2653715 85165339 = (2770351, 96414170) := by decide +kernel
private theorem hPK_v8_4 : pluckerChunk 128 39 39 16 167 5 20 cML_v8 rIL_v8 408 40 6 2770351 96414170 = (2770351, 96414170) := by decide +kernel
private theorem hPK_v8_5 : pluckerChunk 128 39 39 16 167 5 20 cML_v8 rIL_v8 408 6 0 2770351 96414170 = (2770351, 96414170) := by decide +kernel
private theorem hPK_v8 : pluckerUGFast 128 39 39 16 167 5 = (2770351, 96414170) := by
  apply pluckerUGFast_of_chunk hMF_v8 hsB_v8 hML_v8 hRL_v8
  rw [show 39 + 167 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_0]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_1]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_2]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_3]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_4]
  exact hPK_v8_5

theorem checked8_1761 : proved 1761 2030 device8 := by
  change skewCheck 1761 2030 8500000 16 ⟨94, 128, 39, 39, 16, 5, 125⟩ = true
  exact skewCheck_of_vals hTS_v8 hTR_v8 hPK_z8 hPK_v8 (by decide +kernel)

def device17 : Device := ⟨⟨78, 107, 31, 31, 11, 5, 130⟩, 8500000, 11⟩

private def cML_z17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_z17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem hMF_z17 : cFastB 31 31 11 138 31 31 = 252 := by decide +kernel
private theorem hsB_z17 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_z17 : buildCMid 31 31 11 138 (nmin (107 + 1) 31) 0 = cML_z17 := by decide +kernel
private theorem hRL_z17 : buildRInf 11 252 200 1 = rIL_z17 := by decide +kernel
private theorem hPK_z17_0 : pluckerChunk 107 31 31 11 138 11 15 cML_z17 rIL_z17 252 40 129 0 0 = (396905, 6589099) := by decide +kernel
private theorem hPK_z17_1 : pluckerChunk 107 31 31 11 138 11 15 cML_z17 rIL_z17 252 40 89 396905 6589099 = (885505, 26894259) := by decide +kernel
private theorem hPK_z17_2 : pluckerChunk 107 31 31 11 138 11 15 cML_z17 rIL_z17 252 40 49 885505 26894259 = (990299, 34742495) := by decide +kernel
private theorem hPK_z17_3 : pluckerChunk 107 31 31 11 138 11 15 cML_z17 rIL_z17 252 40 9 990299 34742495 = (990299, 34742495) := by decide +kernel
private theorem hPK_z17_4 : pluckerChunk 107 31 31 11 138 11 15 cML_z17 rIL_z17 252 9 0 990299 34742495 = (990299, 34742495) := by decide +kernel
private theorem hPK_z17 : pluckerUGFast 107 31 31 11 138 11 = (990299, 34742495) := by
  apply pluckerUGFast_of_chunk hMF_z17 hsB_z17 hML_z17 hRL_z17
  rw [show 31 + 138 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_z17_0]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_z17_1]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_z17_2]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_z17_3]
  exact hPK_z17_4
private def cML_v17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_v17 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244]
private theorem hMF_v17 : cFastB 31 31 11 138 31 31 = 252 := by decide +kernel
private theorem hsB_v17 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_v17 : buildCMid 31 31 11 138 (nmin (107 + 1) 31) 0 = cML_v17 := by decide +kernel
private theorem hRL_v17 : buildRInf 5 252 200 1 = rIL_v17 := by decide +kernel
private theorem hTS_v17 : triStatsFast 107 31 31 11 = (23310, 1421616, 450812) := by decide +kernel
private theorem hTR_v17_0 : triRankChunk 78 31 31 11 80 28 0 = 349580 := by decide +kernel
private theorem hTR_v17_1 : triRankChunk 78 31 31 11 28 0 349580 = 534959 := by decide +kernel
private theorem hTR_v17 : triRankFastB 78 107 31 31 11 = 534959 := by
  apply triRankFastB_of_chunk
  rw [show 107 + 1 = 80 + 28 by decide, triRankChunk_add, Nat.zero_add, hTR_v17_0]
  exact hTR_v17_1
private theorem hPK_v17_0 : pluckerChunk 107 31 31 11 138 5 15 cML_v17 rIL_v17 252 40 129 0 0 = (429253, 4407793) := by decide +kernel
private theorem hPK_v17_1 : pluckerChunk 107 31 31 11 138 5 15 cML_v17 rIL_v17 252 40 89 429253 4407793 = (998157, 23655891) := by decide +kernel
private theorem hPK_v17_2 : pluckerChunk 107 31 31 11 138 5 15 cML_v17 rIL_v17 252 40 49 998157 23655891 = (1169677, 35504039) := by decide +kernel
private theorem hPK_v17_3 : pluckerChunk 107 31 31 11 138 5 15 cML_v17 rIL_v17 252 40 9 1169677 35504039 = (1170126, 35549196) := by decide +kernel
private theorem hPK_v17_4 : pluckerChunk 107 31 31 11 138 5 15 cML_v17 rIL_v17 252 9 0 1170126 35549196 = (1170126, 35549196) := by decide +kernel
private theorem hPK_v17 : pluckerUGFast 107 31 31 11 138 5 = (1170126, 35549196) := by
  apply pluckerUGFast_of_chunk hMF_v17 hsB_v17 hML_v17 hRL_v17
  rw [show 31 + 138 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_v17_0]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_v17_1]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_v17_2]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_v17_3]
  exact hPK_v17_4

theorem checked17_2341 : proved 2341 2600 device17 := by
  change skewCheck 2341 2600 8500000 11 ⟨78, 107, 31, 31, 11, 5, 130⟩ = true
  exact skewCheck_of_vals hTS_v17 hTR_v17 hPK_z17 hPK_v17 (by decide +kernel)

def device26 : Device := ⟨⟨64, 88, 25, 25, 9, 3, 119⟩, 8500000, 9⟩

private def cML_z26 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_z26 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154]
private theorem hMF_z26 : cFastB 25 25 9 113 25 25 = 170 := by decide +kernel
private theorem hsB_z26 : Nat.sqrt 170 = 13 := by decide +kernel
private theorem hML_z26 : buildCMid 25 25 9 113 (nmin (88 + 1) 25) 0 = cML_z26 := by decide +kernel
private theorem hRL_z26 : buildRInf 9 170 200 1 = rIL_z26 := by decide +kernel
private theorem hPK_z26_0 : pluckerChunk 88 25 25 9 113 9 13 cML_z26 rIL_z26 170 40 98 0 0 = (248726, 4072325) := by decide +kernel
private theorem hPK_z26_1 : pluckerChunk 88 25 25 9 113 9 13 cML_z26 rIL_z26 170 40 58 248726 4072325 = (447446, 12621619) := by decide +kernel
private theorem hPK_z26_2 : pluckerChunk 88 25 25 9 113 9 13 cML_z26 rIL_z26 170 40 18 447446 12621619 = (455867, 13233994) := by decide +kernel
private theorem hPK_z26_3 : pluckerChunk 88 25 25 9 113 9 13 cML_z26 rIL_z26 170 18 0 455867 13233994 = (455867, 13233994) := by decide +kernel
private theorem hPK_z26 : pluckerUGFast 88 25 25 9 113 9 = (455867, 13233994) := by
  apply pluckerUGFast_of_chunk hMF_z26 hsB_z26 hML_z26 hRL_z26
  rw [show 25 + 113 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_z26_0]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_z26_1]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_z26_2]
  exact hPK_z26_3
private def cML_v26 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_v26 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164]
private theorem hMF_v26 : cFastB 25 25 9 113 25 25 = 170 := by decide +kernel
private theorem hsB_v26 : Nat.sqrt 170 = 13 := by decide +kernel
private theorem hML_v26 : buildCMid 25 25 9 113 (nmin (88 + 1) 25) 0 = cML_v26 := by decide +kernel
private theorem hRL_v26 : buildRInf 3 170 200 1 = rIL_v26 := by decide +kernel
private theorem hTS_v26 : triStatsFast 88 25 25 9 = (13005, 650760, 202980) := by decide +kernel
private theorem hTR_v26_0 : triRankChunk 64 25 25 9 80 9 0 = 235935 := by decide +kernel
private theorem hTR_v26_1 : triRankChunk 64 25 25 9 9 0 235935 = 245505 := by decide +kernel
private theorem hTR_v26 : triRankFastB 64 88 25 25 9 = 245505 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_v26_0]
  exact hTR_v26_1
private theorem hPK_v26_0 : pluckerChunk 88 25 25 9 113 3 13 cML_v26 rIL_v26 170 40 98 0 0 = (277110, 2651463) := by decide +kernel
private theorem hPK_v26_1 : pluckerChunk 88 25 25 9 113 3 13 cML_v26 rIL_v26 170 40 58 277110 2651463 = (532949, 11706968) := by decide +kernel
private theorem hPK_v26_2 : pluckerChunk 88 25 25 9 113 3 13 cML_v26 rIL_v26 170 40 18 532949 11706968 = (561664, 13600280) := by decide +kernel
private theorem hPK_v26_3 : pluckerChunk 88 25 25 9 113 3 13 cML_v26 rIL_v26 170 18 0 561664 13600280 = (561664, 13600280) := by decide +kernel
private theorem hPK_v26 : pluckerUGFast 88 25 25 9 113 3 = (561664, 13600280) := by
  apply pluckerUGFast_of_chunk hMF_v26 hsB_v26 hML_v26 hRL_v26
  rw [show 25 + 113 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_v26_0]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_v26_1]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_v26_2]
  exact hPK_v26_3

theorem checked26_2601 : proved 2601 2900 device26 := by
  change skewCheck 2601 2900 8500000 9 ⟨64, 88, 25, 25, 9, 3, 119⟩ = true
  exact skewCheck_of_vals hTS_v26 hTR_v26 hPK_z26 hPK_v26 (by decide +kernel)

def device35 : Device := ⟨⟨51, 70, 19, 19, 7, 1, 153⟩, 8500000, 7⟩

private def cML_z35 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_z35 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98]
private theorem hMF_z35 : cFastB 19 19 7 89 19 19 = 104 := by decide +kernel
private theorem hsB_z35 : Nat.sqrt 104 = 10 := by decide +kernel
private theorem hML_z35 : buildCMid 19 19 7 89 (nmin (70 + 1) 19) 0 = cML_z35 := by decide +kernel
private theorem hRL_z35 : buildRInf 7 104 200 1 = rIL_z35 := by decide +kernel
private theorem hPK_z35_0 : pluckerChunk 70 19 19 7 89 7 10 cML_z35 rIL_z35 104 40 68 0 0 = (129566, 2108184) := by decide +kernel
private theorem hPK_z35_1 : pluckerChunk 70 19 19 7 89 7 10 cML_z35 rIL_z35 104 40 28 129566 2108184 = (179952, 4191747) := by decide +kernel
private theorem hPK_z35_2 : pluckerChunk 70 19 19 7 89 7 10 cML_z35 rIL_z35 104 28 0 179952 4191747 = (179952, 4191747) := by decide +kernel
private theorem hPK_z35 : pluckerUGFast 70 19 19 7 89 7 = (179952, 4191747) := by
  apply pluckerUGFast_of_chunk hMF_z35 hsB_z35 hML_z35 hRL_z35
  rw [show 19 + 89 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_z35_0]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_z35_1]
  exact hPK_z35_2
private def cML_v35 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_v35 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem hMF_v35 : cFastB 19 19 7 89 19 19 = 104 := by decide +kernel
private theorem hsB_v35 : Nat.sqrt 104 = 10 := by decide +kernel
private theorem hML_v35 : buildCMid 19 19 7 89 (nmin (70 + 1) 19) 0 = cML_v35 := by decide +kernel
private theorem hRL_v35 : buildRInf 1 104 200 1 = rIL_v35 := by decide +kernel
private theorem hTS_v35 : triStatsFast 70 19 19 7 = (6396, 253240, 75980) := by decide +kernel
private theorem hTR_v35_0 : triRankChunk 51 19 19 7 71 0 0 = 97476 := by decide +kernel
private theorem hTR_v35 : triRankFastB 51 70 19 19 7 = 97476 := by
  apply triRankFastB_of_chunk
  exact hTR_v35_0
private theorem hPK_v35_0 : pluckerChunk 70 19 19 7 89 1 10 cML_v35 rIL_v35 104 40 68 0 0 = (152158, 1352396) := by decide +kernel
private theorem hPK_v35_1 : pluckerChunk 70 19 19 7 89 1 10 cML_v35 rIL_v35 104 40 28 152158 1352396 = (236543, 4295569) := by decide +kernel
private theorem hPK_v35_2 : pluckerChunk 70 19 19 7 89 1 10 cML_v35 rIL_v35 104 28 0 236543 4295569 = (237016, 4325654) := by decide +kernel
private theorem hPK_v35 : pluckerUGFast 70 19 19 7 89 1 = (237016, 4325654) := by
  apply pluckerUGFast_of_chunk hMF_v35 hsB_v35 hML_v35 hRL_v35
  rw [show 19 + 89 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_v35_0]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_v35_1]
  exact hPK_v35_2

theorem checked35_2601 : proved 2601 2900 device35 := by
  change skewCheck 2601 2900 8500000 7 ⟨51, 70, 19, 19, 7, 1, 153⟩ = true
  exact skewCheck_of_vals hTS_v35 hTR_v35 hPK_z35 hPK_v35 (by decide +kernel)

def device44 : Device := ⟨⟨41, 56, 17, 17, 7, 0, 176⟩, 99, 0⟩

private def cML_z44 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_z44 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem hMF_z44 : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem hsB_z44 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_z44 : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_z44 := by decide +kernel
private theorem hRL_z44 : buildRInf 0 88 200 1 = rIL_z44 := by decide +kernel
private theorem hPK_z44_0 : pluckerChunk 56 17 17 7 73 0 9 cML_z44 rIL_z44 88 40 50 0 0 = (102722, 795086) := by decide +kernel
private theorem hPK_z44_1 : pluckerChunk 56 17 17 7 73 0 9 cML_z44 rIL_z44 88 40 10 102722 795086 = (136925, 1836410) := by decide +kernel
private theorem hPK_z44_2 : pluckerChunk 56 17 17 7 73 0 9 cML_z44 rIL_z44 88 10 0 136925 1836410 = (136925, 1836410) := by decide +kernel
private theorem hPK_z44 : pluckerUGFast 56 17 17 7 73 0 = (136925, 1836410) := by
  apply pluckerUGFast_of_chunk hMF_z44 hsB_z44 hML_z44 hRL_z44
  rw [show 17 + 73 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_z44_0]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_z44_1]
  exact hPK_z44_2
private def cML_v44 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_v44 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem hMF_v44 : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem hsB_v44 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_v44 : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_v44 := by decide +kernel
private theorem hRL_v44 : buildRInf 0 88 200 1 = rIL_v44 := by decide +kernel
private theorem hTS_v44 : triStatsFast 56 17 17 7 = (4268, 136972, 45800) := by decide +kernel
private theorem hTR_v44_0 : triRankChunk 41 17 17 7 57 0 0 = 51847 := by decide +kernel
private theorem hTR_v44 : triRankFastB 41 56 17 17 7 = 51847 := by
  apply triRankFastB_of_chunk
  exact hTR_v44_0
private theorem hPK_v44_0 : pluckerChunk 56 17 17 7 73 0 9 cML_v44 rIL_v44 88 40 50 0 0 = (102722, 795086) := by decide +kernel
private theorem hPK_v44_1 : pluckerChunk 56 17 17 7 73 0 9 cML_v44 rIL_v44 88 40 10 102722 795086 = (136925, 1836410) := by decide +kernel
private theorem hPK_v44_2 : pluckerChunk 56 17 17 7 73 0 9 cML_v44 rIL_v44 88 10 0 136925 1836410 = (136925, 1836410) := by decide +kernel
private theorem hPK_v44 : pluckerUGFast 56 17 17 7 73 0 = (136925, 1836410) := by
  apply pluckerUGFast_of_chunk hMF_v44 hsB_v44 hML_v44 hRL_v44
  rw [show 17 + 73 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_v44_0]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_v44_1]
  exact hPK_v44_2

theorem checked44_2031 : proved 2031 2340 device44 := by
  change skewCheck 2031 2340 99 0 ⟨41, 56, 17, 17, 7, 0, 176⟩ = true
  exact skewCheck_of_vals hTS_v44 hTR_v44 hPK_z44 hPK_v44 (by decide +kernel)

def device53 : Device := ⟨⟨30, 41, 12, 12, 4, 0, 215⟩, 99, 0⟩

private def cML_z53 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_z53 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_z53 : cFastB 12 12 4 53 12 12 = 45 := by decide +kernel
private theorem hsB_z53 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem hML_z53 : buildCMid 12 12 4 53 (nmin (41 + 1) 12) 0 = cML_z53 := by decide +kernel
private theorem hRL_z53 : buildRInf 0 45 200 1 = rIL_z53 := by decide +kernel
private theorem hPK_z53_0 : pluckerChunk 41 12 12 4 53 0 6 cML_z53 rIL_z53 45 40 25 0 0 = (35736, 321672) := by decide +kernel
private theorem hPK_z53_1 : pluckerChunk 41 12 12 4 53 0 6 cML_z53 rIL_z53 45 25 0 35736 321672 = (37773, 383824) := by decide +kernel
private theorem hPK_z53 : pluckerUGFast 41 12 12 4 53 0 = (37773, 383824) := by
  apply pluckerUGFast_of_chunk hMF_z53 hsB_z53 hML_z53 hRL_z53
  rw [show 12 + 53 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_z53_0]
  exact hPK_z53_1
private def cML_v53 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_v53 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_v53 : cFastB 12 12 4 53 12 12 = 45 := by decide +kernel
private theorem hsB_v53 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem hML_v53 : buildCMid 12 12 4 53 (nmin (41 + 1) 12) 0 = cML_v53 := by decide +kernel
private theorem hRL_v53 : buildRInf 0 45 200 1 = rIL_v53 := by decide +kernel
private theorem hTS_v53 : triStatsFast 41 12 12 4 = (1620, 37875, 11850) := by decide +kernel
private theorem hTR_v53_0 : triRankChunk 30 12 12 4 42 0 0 = 14605 := by decide +kernel
private theorem hTR_v53 : triRankFastB 30 41 12 12 4 = 14605 := by
  apply triRankFastB_of_chunk
  exact hTR_v53_0
private theorem hPK_v53_0 : pluckerChunk 41 12 12 4 53 0 6 cML_v53 rIL_v53 45 40 25 0 0 = (35736, 321672) := by decide +kernel
private theorem hPK_v53_1 : pluckerChunk 41 12 12 4 53 0 6 cML_v53 rIL_v53 45 25 0 35736 321672 = (37773, 383824) := by decide +kernel
private theorem hPK_v53 : pluckerUGFast 41 12 12 4 53 0 = (37773, 383824) := by
  apply pluckerUGFast_of_chunk hMF_v53 hsB_v53 hML_v53 hRL_v53
  rw [show 12 + 53 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_v53_0]
  exact hPK_v53_1

theorem checked53_2901 : proved 2901 3200 device53 := by
  change skewCheck 2901 3200 99 0 ⟨30, 41, 12, 12, 4, 0, 215⟩ = true
  exact skewCheck_of_vals hTS_v53 hTR_v53 hPK_z53 hPK_v53 (by decide +kernel)


end Koala7039.Projection
