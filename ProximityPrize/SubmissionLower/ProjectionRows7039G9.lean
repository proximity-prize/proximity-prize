import ProximityPrize.SubmissionLower.ProjectionRule7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 24000
namespace Koala7039.Projection
open Koala7000.MiddleBanks
def device9 : Device := ⟨⟨94, 128, 40, 40, 17, 25, 181⟩, 201, 0⟩

private def cML_z9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_z9 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420]
private theorem hMF_z9 : cFastB 40 40 17 168 40 40 = 432 := by decide +kernel
private theorem hsB_z9 : Nat.sqrt 432 = 20 := by decide +kernel
private theorem hML_z9 : buildCMid 40 40 17 168 (nmin (128 + 1) 40) 0 = cML_z9 := by decide +kernel
private theorem hRL_z9 : buildRInf 0 432 200 1 = rIL_z9 := by decide +kernel
private theorem hPK_z9_0 : pluckerChunk 128 40 40 17 168 0 20 cML_z9 rIL_z9 432 40 168 0 0 = (655822, 2650415) := by decide +kernel
private theorem hPK_z9_1 : pluckerChunk 128 40 40 17 168 0 20 cML_z9 rIL_z9 432 40 128 655822 2650415 = (2240137, 28856508) := by decide +kernel
private theorem hPK_z9_2 : pluckerChunk 128 40 40 17 168 0 20 cML_z9 rIL_z9 432 40 88 2240137 28856508 = (3185817, 77694828) := by decide +kernel
private theorem hPK_z9_3 : pluckerChunk 128 40 40 17 168 0 20 cML_z9 rIL_z9 432 40 48 3185817 77694828 = (3464913, 101906371) := by decide +kernel
private theorem hPK_z9_4 : pluckerChunk 128 40 40 17 168 0 20 cML_z9 rIL_z9 432 40 8 3464913 101906371 = (3466979, 102149761) := by decide +kernel
private theorem hPK_z9_5 : pluckerChunk 128 40 40 17 168 0 20 cML_z9 rIL_z9 432 8 0 3466979 102149761 = (3466979, 102149761) := by decide +kernel
private theorem hPK_z9 : pluckerUGFast 128 40 40 17 168 0 = (3466979, 102149761) := by
  apply pluckerUGFast_of_chunk hMF_z9 hsB_z9 hML_z9 hRL_z9
  rw [show 40 + 168 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_0]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_1]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_2]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_3]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_4]
  exact hPK_z9_5
private def cML_v9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_v9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397]
private theorem hMF_v9 : cFastB 40 40 17 168 40 40 = 432 := by decide +kernel
private theorem hsB_v9 : Nat.sqrt 432 = 20 := by decide +kernel
private theorem hML_v9 : buildCMid 40 40 17 168 (nmin (128 + 1) 40) 0 = cML_v9 := by decide +kernel
private theorem hRL_v9 : buildRInf 25 432 200 1 = rIL_v9 := by decide +kernel
private theorem hTS_v9 : triStatsFast 128 40 40 17 = (47088, 3468348, 1204059) := by decide +kernel
private theorem hTR_v9_0 : triRankChunk 94 40 40 17 80 49 0 = 526272 := by decide +kernel
private theorem hTR_v9_1 : triRankChunk 94 40 40 17 49 0 526272 = 1294116 := by decide +kernel
private theorem hTR_v9 : triRankFastB 94 128 40 40 17 = 1294116 := by
  apply triRankFastB_of_chunk
  rw [show 128 + 1 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_v9_0]
  exact hTR_v9_1
private theorem hPK_v9_0 : pluckerChunk 128 40 40 17 168 25 20 cML_v9 rIL_v9 432 40 168 0 0 = (507329, 14748257) := by decide +kernel
private theorem hPK_v9_1 : pluckerChunk 128 40 40 17 168 25 20 cML_v9 rIL_v9 432 40 128 507329 14748257 = (1526716, 63785761) := by decide +kernel
private theorem hPK_v9_2 : pluckerChunk 128 40 40 17 168 25 20 cML_v9 rIL_v9 432 40 88 1526716 63785761 = (1860016, 91911193) := by decide +kernel
private theorem hPK_v9_3 : pluckerChunk 128 40 40 17 168 25 20 cML_v9 rIL_v9 432 40 48 1860016 91911193 = (1861882, 92131085) := by decide +kernel
private theorem hPK_v9_4 : pluckerChunk 128 40 40 17 168 25 20 cML_v9 rIL_v9 432 40 8 1861882 92131085 = (1861882, 92131085) := by decide +kernel
private theorem hPK_v9_5 : pluckerChunk 128 40 40 17 168 25 20 cML_v9 rIL_v9 432 8 0 1861882 92131085 = (1861882, 92131085) := by decide +kernel
private theorem hPK_v9 : pluckerUGFast 128 40 40 17 168 25 = (1861882, 92131085) := by
  apply pluckerUGFast_of_chunk hMF_v9 hsB_v9 hML_v9 hRL_v9
  rw [show 40 + 168 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_0]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_1]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_2]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_3]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_4]
  exact hPK_v9_5

theorem checked9_1761 : proved 1761 2030 device9 := by
  change skewCheck 1761 2030 201 0 ⟨94, 128, 40, 40, 17, 25, 181⟩ = true
  exact skewCheck_of_vals hTS_v9 hTR_v9 hPK_z9 hPK_v9 (by decide +kernel)

def device18 : Device := ⟨⟨75, 102, 32, 32, 15, 10, 87⟩, 199, 1⟩

private def cML_z18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 183, 197, 210, 222, 233, 243, 252, 260, 267, 273, 278, 282, 285, 287]
private def rIL_z18 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286]
private theorem hMF_z18 : cFastB 32 32 15 134 32 32 = 288 := by decide +kernel
private theorem hsB_z18 : Nat.sqrt 288 = 16 := by decide +kernel
private theorem hML_z18 : buildCMid 32 32 15 134 (nmin (102 + 1) 32) 0 = cML_z18 := by decide +kernel
private theorem hRL_z18 : buildRInf 1 288 200 1 = rIL_z18 := by decide +kernel
private theorem hPK_z18_0 : pluckerChunk 102 32 32 15 134 1 16 cML_z18 rIL_z18 288 40 126 0 0 = (456867, 2497147) := by decide +kernel
private theorem hPK_z18_1 : pluckerChunk 102 32 32 15 134 1 16 cML_z18 rIL_z18 288 40 86 456867 2497147 = (1154099, 19527487) := by decide +kernel
private theorem hPK_z18_2 : pluckerChunk 102 32 32 15 134 1 16 cML_z18 rIL_z18 288 40 46 1154099 19527487 = (1399928, 34226582) := by decide +kernel
private theorem hPK_z18_3 : pluckerChunk 102 32 32 15 134 1 16 cML_z18 rIL_z18 288 40 6 1399928 34226582 = (1404526, 34637150) := by decide +kernel
private theorem hPK_z18_4 : pluckerChunk 102 32 32 15 134 1 16 cML_z18 rIL_z18 288 6 0 1404526 34637150 = (1404526, 34637150) := by decide +kernel
private theorem hPK_z18 : pluckerUGFast 102 32 32 15 134 1 = (1404526, 34637150) := by
  apply pluckerUGFast_of_chunk hMF_z18 hsB_z18 hML_z18 hRL_z18
  rw [show 32 + 134 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_z18_0]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_z18_1]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_z18_2]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_z18_3]
  exact hPK_z18_4
private def cML_v18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 183, 197, 210, 222, 233, 243, 252, 260, 267, 273, 278, 282, 285, 287]
private def rIL_v18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276]
private theorem hMF_v18 : cFastB 32 32 15 134 32 32 = 288 := by decide +kernel
private theorem hsB_v18 : Nat.sqrt 288 = 16 := by decide +kernel
private theorem hML_v18 : buildCMid 32 32 15 134 (nmin (102 + 1) 32) 0 = cML_v18 := by decide +kernel
private theorem hRL_v18 : buildRInf 10 288 200 1 = rIL_v18 := by decide +kernel
private theorem hTS_v18 : triStatsFast 102 32 32 15 = (25056, 1471368, 515784) := by decide +kernel
private theorem hTR_v18_0 : triRankChunk 75 32 32 15 80 23 0 = 423137 := by decide +kernel
private theorem hTR_v18_1 : triRankChunk 75 32 32 15 23 0 423137 = 551219 := by decide +kernel
private theorem hTR_v18 : triRankFastB 75 102 32 32 15 = 551219 := by
  apply triRankFastB_of_chunk
  rw [show 102 + 1 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_v18_0]
  exact hTR_v18_1
private theorem hPK_v18_0 : pluckerChunk 102 32 32 15 134 10 16 cML_v18 rIL_v18 288 40 126 0 0 = (404347, 6092173) := by decide +kernel
private theorem hPK_v18_1 : pluckerChunk 102 32 32 15 134 10 16 cML_v18 rIL_v18 288 40 86 404347 6092173 = (930022, 26425385) := by decide +kernel
private theorem hPK_v18_2 : pluckerChunk 102 32 32 15 134 10 16 cML_v18 rIL_v18 288 40 46 930022 26425385 = (1028472, 33449349) := by decide +kernel
private theorem hPK_v18_3 : pluckerChunk 102 32 32 15 134 10 16 cML_v18 rIL_v18 288 40 6 1028472 33449349 = (1028472, 33449349) := by decide +kernel
private theorem hPK_v18_4 : pluckerChunk 102 32 32 15 134 10 16 cML_v18 rIL_v18 288 6 0 1028472 33449349 = (1028472, 33449349) := by decide +kernel
private theorem hPK_v18 : pluckerUGFast 102 32 32 15 134 10 = (1028472, 33449349) := by
  apply pluckerUGFast_of_chunk hMF_v18 hsB_v18 hML_v18 hRL_v18
  rw [show 32 + 134 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_v18_0]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_v18_1]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_v18_2]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_v18_3]
  exact hPK_v18_4

theorem checked18_2341 : proved 2341 2600 device18 := by
  change skewCheck 2341 2600 199 1 ⟨75, 102, 32, 32, 15, 10, 87⟩ = true
  exact skewCheck_of_vals hTS_v18 hTR_v18 hPK_z18 hPK_v18 (by decide +kernel)

def device27 : Device := ⟨⟨57, 78, 23, 23, 9, 3, 117⟩, 229, 0⟩

private def cML_z27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_z27 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144]
private theorem hMF_z27 : cFastB 23 23 9 101 23 23 = 150 := by decide +kernel
private theorem hsB_z27 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem hML_z27 : buildCMid 23 23 9 101 (nmin (78 + 1) 23) 0 = cML_z27 := by decide +kernel
private theorem hRL_z27 : buildRInf 0 150 200 1 = rIL_z27 := by decide +kernel
private theorem hPK_z27_0 : pluckerChunk 78 23 23 9 101 0 12 cML_z27 rIL_z27 150 40 84 0 0 = (234697, 1408948) := by decide +kernel
private theorem hPK_z27_1 : pluckerChunk 78 23 23 9 101 0 12 cML_z27 rIL_z27 150 40 44 234697 1408948 = (434772, 7425086) := by decide +kernel
private theorem hPK_z27_2 : pluckerChunk 78 23 23 9 101 0 12 cML_z27 rIL_z27 150 40 4 434772 7425086 = (450623, 8369412) := by decide +kernel
private theorem hPK_z27_3 : pluckerChunk 78 23 23 9 101 0 12 cML_z27 rIL_z27 150 4 0 450623 8369412 = (450623, 8369412) := by decide +kernel
private theorem hPK_z27 : pluckerUGFast 78 23 23 9 101 0 = (450623, 8369412) := by
  apply pluckerUGFast_of_chunk hMF_z27 hsB_z27 hML_z27 hRL_z27
  rw [show 23 + 101 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_z27_0]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_z27_1]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_z27_2]
  exact hPK_z27_3
private def cML_v27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_v27 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138]
private theorem hMF_v27 : cFastB 23 23 9 101 23 23 = 150 := by decide +kernel
private theorem hsB_v27 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem hML_v27 : buildCMid 23 23 9 101 (nmin (78 + 1) 23) 0 = cML_v27 := by decide +kernel
private theorem hRL_v27 : buildRInf 3 150 200 1 = rIL_v27 := by decide +kernel
private theorem hTS_v27 : triStatsFast 78 23 23 9 = (10125, 451075, 146825) := by decide +kernel
private theorem hTR_v27_0 : triRankChunk 57 23 23 9 79 0 0 = 170424 := by decide +kernel
private theorem hTR_v27 : triRankFastB 57 78 23 23 9 = 170424 := by
  apply triRankFastB_of_chunk
  exact hTR_v27_0
private theorem hPK_v27_0 : pluckerChunk 78 23 23 9 101 3 12 cML_v27 rIL_v27 150 40 84 0 0 = (218391, 2208974) := by decide +kernel
private theorem hPK_v27_1 : pluckerChunk 78 23 23 9 101 3 12 cML_v27 rIL_v27 150 40 44 218391 2208974 = (378470, 7955477) := by decide +kernel
private theorem hPK_v27_2 : pluckerChunk 78 23 23 9 101 3 12 cML_v27 rIL_v27 150 40 4 378470 7955477 = (383510, 8282678) := by decide +kernel
private theorem hPK_v27_3 : pluckerChunk 78 23 23 9 101 3 12 cML_v27 rIL_v27 150 4 0 383510 8282678 = (383510, 8282678) := by decide +kernel
private theorem hPK_v27 : pluckerUGFast 78 23 23 9 101 3 = (383510, 8282678) := by
  apply pluckerUGFast_of_chunk hMF_v27 hsB_v27 hML_v27 hRL_v27
  rw [show 23 + 101 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_v27_0]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_v27_1]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_v27_2]
  exact hPK_v27_3

theorem checked27_1761 : proved 1761 2030 device27 := by
  change skewCheck 1761 2030 229 0 ⟨57, 78, 23, 23, 9, 3, 117⟩ = true
  exact skewCheck_of_vals hTS_v27 hTR_v27 hPK_z27 hPK_v27 (by decide +kernel)

def device36 : Device := ⟨⟨49, 67, 20, 20, 8, 1, 123⟩, 229, 0⟩

private def cML_z36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_z36 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem hMF_z36 : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem hsB_z36 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem hML_z36 : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_z36 := by decide +kernel
private theorem hRL_z36 : buildRInf 0 117 200 1 = rIL_z36 := by decide +kernel
private theorem hPK_z36_0 : pluckerChunk 67 20 20 8 87 0 10 cML_z36 rIL_z36 117 40 67 0 0 = (162668, 1111062) := by decide +kernel
private theorem hPK_z36_1 : pluckerChunk 67 20 20 8 87 0 10 cML_z36 rIL_z36 117 40 27 162668 1111062 = (259152, 4112562) := by decide +kernel
private theorem hPK_z36_2 : pluckerChunk 67 20 20 8 87 0 10 cML_z36 rIL_z36 117 27 0 259152 4112562 = (259884, 4156234) := by decide +kernel
private theorem hPK_z36 : pluckerUGFast 67 20 20 8 87 0 = (259884, 4156234) := by
  apply pluckerUGFast_of_chunk hMF_z36 hsB_z36 hML_z36 hRL_z36
  rw [show 20 + 87 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_z36_0]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_z36_1]
  exact hPK_z36_2
private def cML_v36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_v36 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem hMF_v36 : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem hsB_v36 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem hML_v36 : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_v36 := by decide +kernel
private theorem hRL_v36 : buildRInf 1 117 200 1 = rIL_v36 := by decide +kernel
private theorem hTS_v36 : triStatsFast 67 20 20 8 = (6786, 260052, 85626) := by decide +kernel
private theorem hTR_v36_0 : triRankChunk 49 20 20 8 68 0 0 = 98324 := by decide +kernel
private theorem hTR_v36 : triRankFastB 49 67 20 20 8 = 98324 := by
  apply triRankFastB_of_chunk
  exact hTR_v36_0
private theorem hPK_v36_0 : pluckerChunk 67 20 20 8 87 1 10 cML_v36 rIL_v36 117 40 67 0 0 = (157349, 1317414) := by decide +kernel
private theorem hPK_v36_1 : pluckerChunk 67 20 20 8 87 1 10 cML_v36 rIL_v36 117 40 27 157349 1317414 = (242689, 4130997) := by decide +kernel
private theorem hPK_v36_2 : pluckerChunk 67 20 20 8 87 1 10 cML_v36 rIL_v36 117 27 0 242689 4130997 = (242888, 4143363) := by decide +kernel
private theorem hPK_v36 : pluckerUGFast 67 20 20 8 87 1 = (242888, 4143363) := by
  apply pluckerUGFast_of_chunk hMF_v36 hsB_v36 hML_v36 hRL_v36
  rw [show 20 + 87 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_v36_0]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_v36_1]
  exact hPK_v36_2

theorem checked36_1761 : proved 1761 2030 device36 := by
  change skewCheck 1761 2030 229 0 ⟨49, 67, 20, 20, 8, 1, 123⟩ = true
  exact skewCheck_of_vals hTS_v36 hTR_v36 hPK_z36 hPK_v36 (by decide +kernel)

def device45 : Device := ⟨⟨38, 52, 15, 15, 6, 1, 73⟩, 229, 0⟩

private def cML_z45 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_z45 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem hMF_z45 : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem hsB_z45 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_z45 : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_z45 := by decide +kernel
private theorem hRL_z45 : buildRInf 0 70 200 1 = rIL_z45 := by decide +kernel
private theorem hPK_z45_0 : pluckerChunk 52 15 15 6 67 0 8 cML_z45 rIL_z45 70 40 42 0 0 = (76521, 645833) := by decide +kernel
private theorem hPK_z45_1 : pluckerChunk 52 15 15 6 67 0 8 cML_z45 rIL_z45 70 40 2 76521 645833 = (94281, 1196578) := by decide +kernel
private theorem hPK_z45_2 : pluckerChunk 52 15 15 6 67 0 8 cML_z45 rIL_z45 70 2 0 94281 1196578 = (94281, 1196578) := by decide +kernel
private theorem hPK_z45 : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := by
  apply pluckerUGFast_of_chunk hMF_z45 hsB_z45 hML_z45 hRL_z45
  rw [show 15 + 67 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_z45_0]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_z45_1]
  exact hPK_z45_2
private def cML_v45 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_v45 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_v45 : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem hsB_v45 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_v45 : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_v45 := by decide +kernel
private theorem hRL_v45 : buildRInf 1 70 200 1 = rIL_v45 := by decide +kernel
private theorem hTS_v45 : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := by decide +kernel
private theorem hTR_v45_0 : triRankChunk 38 15 15 6 53 0 0 = 36134 := by decide +kernel
private theorem hTR_v45 : triRankFastB 38 52 15 15 6 = 36134 := by
  apply triRankFastB_of_chunk
  exact hTR_v45_0
private theorem hPK_v45_0 : pluckerChunk 52 15 15 6 67 1 8 cML_v45 rIL_v45 70 40 42 0 0 = (72541, 728160) := by decide +kernel
private theorem hPK_v45_1 : pluckerChunk 52 15 15 6 67 1 8 cML_v45 rIL_v45 70 40 2 72541 728160 = (86716, 1191345) := by decide +kernel
private theorem hPK_v45_2 : pluckerChunk 52 15 15 6 67 1 8 cML_v45 rIL_v45 70 2 0 86716 1191345 = (86716, 1191345) := by decide +kernel
private theorem hPK_v45 : pluckerUGFast 52 15 15 6 67 1 = (86716, 1191345) := by
  apply pluckerUGFast_of_chunk hMF_v45 hsB_v45 hML_v45 hRL_v45
  rw [show 15 + 67 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_v45_0]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_v45_1]
  exact hPK_v45_2

theorem checked45_2601 : proved 2601 2900 device45 := by
  change skewCheck 2601 2900 229 0 ⟨38, 52, 15, 15, 6, 1, 73⟩ = true
  exact skewCheck_of_vals hTS_v45 hTR_v45 hPK_z45 hPK_v45 (by decide +kernel)

def device54 : Device := ⟨⟨29, 40, 11, 11, 4, 0, 91⟩, 99, 0⟩

private def cML_z54 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_z54 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem hMF_z54 : cFastB 11 11 4 51 11 11 = 40 := by decide +kernel
private theorem hsB_z54 : Nat.sqrt 40 = 6 := by decide +kernel
private theorem hML_z54 : buildCMid 11 11 4 51 (nmin (40 + 1) 11) 0 = cML_z54 := by decide +kernel
private theorem hRL_z54 : buildRInf 0 40 200 1 = rIL_z54 := by decide +kernel
private theorem hPK_z54_0 : pluckerChunk 40 11 11 4 51 0 6 cML_z54 rIL_z54 40 40 22 0 0 = (30837, 283621) := by decide +kernel
private theorem hPK_z54_1 : pluckerChunk 40 11 11 4 51 0 6 cML_z54 rIL_z54 40 22 0 30837 283621 = (32126, 323562) := by decide +kernel
private theorem hPK_z54 : pluckerUGFast 40 11 11 4 51 0 = (32126, 323562) := by
  apply pluckerUGFast_of_chunk hMF_z54 hsB_z54 hML_z54 hRL_z54
  rw [show 11 + 51 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_z54_0]
  exact hPK_z54_1
private def cML_v54 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_v54 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem hMF_v54 : cFastB 11 11 4 51 11 11 = 40 := by decide +kernel
private theorem hsB_v54 : Nat.sqrt 40 = 6 := by decide +kernel
private theorem hML_v54 : buildCMid 11 11 4 51 (nmin (40 + 1) 11) 0 = cML_v54 := by decide +kernel
private theorem hRL_v54 : buildRInf 0 40 200 1 = rIL_v54 := by decide +kernel
private theorem hTS_v54 : triStatsFast 40 11 11 4 = (1420, 32160, 9650) := by decide +kernel
private theorem hTR_v54_0 : triRankChunk 29 11 11 4 41 0 0 = 12350 := by decide +kernel
private theorem hTR_v54 : triRankFastB 29 40 11 11 4 = 12350 := by
  apply triRankFastB_of_chunk
  exact hTR_v54_0
private theorem hPK_v54_0 : pluckerChunk 40 11 11 4 51 0 6 cML_v54 rIL_v54 40 40 22 0 0 = (30837, 283621) := by decide +kernel
private theorem hPK_v54_1 : pluckerChunk 40 11 11 4 51 0 6 cML_v54 rIL_v54 40 22 0 30837 283621 = (32126, 323562) := by decide +kernel
private theorem hPK_v54 : pluckerUGFast 40 11 11 4 51 0 = (32126, 323562) := by
  apply pluckerUGFast_of_chunk hMF_v54 hsB_v54 hML_v54 hRL_v54
  rw [show 11 + 51 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_v54_0]
  exact hPK_v54_1

theorem checked54_3201 : proved 3201 3429 device54 := by
  change skewCheck 3201 3429 99 0 ⟨29, 40, 11, 11, 4, 0, 91⟩ = true
  exact skewCheck_of_vals hTS_v54 hTR_v54 hPK_z54 hPK_v54 (by decide +kernel)


end Koala7039.Projection
