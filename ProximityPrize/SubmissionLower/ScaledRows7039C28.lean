import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet28 : Device := ⟨⟨95, 130, 38, 38, 13, 12, 142⟩, 8500000, 13⟩

private def cML_z28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 273, 286, 298, 309, 319, 328, 336, 343, 349, 354, 358, 361, 363]
private def rIL_z28 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352]
private theorem hMF_z28 : cFastB 38 38 13 168 38 38 = 364 := by decide +kernel
private theorem hsB_z28 : Nat.sqrt 364 = 19 := by decide +kernel
private theorem hML_z28 : buildCMid 38 38 13 168 (nmin (130 + 1) 38) 0 = cML_z28 := by decide +kernel
private theorem hRL_z28 : buildRInf 13 364 200 1 = rIL_z28 := by decide +kernel
private theorem hPK_z28_0 : pluckerChunk 130 38 38 13 168 13 19 cML_z28 rIL_z28 364 40 166 0 0 = (569420, 9874562) := by decide +kernel
private theorem hPK_z28_1 : pluckerChunk 130 38 38 13 168 13 19 cML_z28 rIL_z28 364 40 126 569420 9874562 = (1618083, 50163391) := by decide +kernel
private theorem hPK_z28_2 : pluckerChunk 130 38 38 13 168 13 19 cML_z28 rIL_z28 364 40 86 1618083 50163391 = (2084528, 85821599) := by decide +kernel
private theorem hPK_z28_3 : pluckerChunk 130 38 38 13 168 13 19 cML_z28 rIL_z28 364 40 46 2084528 85821599 = (2116503, 89271115) := by decide +kernel
private theorem hPK_z28_4 : pluckerChunk 130 38 38 13 168 13 19 cML_z28 rIL_z28 364 40 6 2116503 89271115 = (2116503, 89271115) := by decide +kernel
private theorem hPK_z28_5 : pluckerChunk 130 38 38 13 168 13 19 cML_z28 rIL_z28 364 6 0 2116503 89271115 = (2116503, 89271115) := by decide +kernel
private theorem hPK_z28 : pluckerUGFast 130 38 38 13 168 13 = (2116503, 89271115) := by
  apply pluckerUGFast_of_chunk hMF_z28 hsB_z28 hML_z28 hRL_z28
  rw [show 38 + 168 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_z28_0]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_z28_1]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_z28_2]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_z28_3]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_z28_4]
  exact hPK_z28_5
private def cML_v28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 273, 286, 298, 309, 319, 328, 336, 343, 349, 354, 358, 361, 363]
private def rIL_v28 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342]
private theorem hMF_v28 : cFastB 38 38 13 168 38 38 = 364 := by decide +kernel
private theorem hsB_v28 : Nat.sqrt 364 = 19 := by decide +kernel
private theorem hML_v28 : buildCMid 38 38 13 168 (nmin (130 + 1) 38) 0 = cML_v28 := by decide +kernel
private theorem hRL_v28 : buildRInf 12 364 200 1 = rIL_v28 := by decide +kernel
private theorem hTS_v28 : triStatsFast 130 38 38 13 = (40768, 3024021, 962234) := by decide +kernel
private theorem hTR_v28_0 : triRankChunk 95 38 38 13 80 51 0 = 421781 := by decide +kernel
private theorem hTR_v28_1 : triRankChunk 95 38 38 13 51 0 421781 = 1139680 := by decide +kernel
private theorem hTR_v28 : triRankFastB 95 130 38 38 13 = 1139680 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_v28_0]
  exact hTR_v28_1
private theorem hPK_v28_0 : pluckerChunk 130 38 38 13 168 12 19 cML_v28 rIL_v28 364 40 166 0 0 = (575162, 9397773) := by decide +kernel
private theorem hPK_v28_1 : pluckerChunk 130 38 38 13 168 12 19 cML_v28 rIL_v28 364 40 126 575162 9397773 = (1640461, 49129046) := by decide +kernel
private theorem hPK_v28_2 : pluckerChunk 130 38 38 13 168 12 19 cML_v28 rIL_v28 364 40 86 1640461 49129046 = (2123662, 85560459) := by decide +kernel
private theorem hPK_v28_3 : pluckerChunk 130 38 38 13 168 12 19 cML_v28 rIL_v28 364 40 46 2123662 85560459 = (2161194, 89571371) := by decide +kernel
private theorem hPK_v28_4 : pluckerChunk 130 38 38 13 168 12 19 cML_v28 rIL_v28 364 40 6 2161194 89571371 = (2161194, 89571371) := by decide +kernel
private theorem hPK_v28_5 : pluckerChunk 130 38 38 13 168 12 19 cML_v28 rIL_v28 364 6 0 2161194 89571371 = (2161194, 89571371) := by decide +kernel
private theorem hPK_v28 : pluckerUGFast 130 38 38 13 168 12 = (2161194, 89571371) := by
  apply pluckerUGFast_of_chunk hMF_v28 hsB_v28 hML_v28 hRL_v28
  rw [show 38 + 168 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_v28_0]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_v28_1]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_v28_2]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_v28_3]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_v28_4]
  exact hPK_v28_5

theorem entry28_2901 : proved 2901 3200 sheet28 := by
  change skewCheck 2901 3200 8500000 13 ⟨95, 130, 38, 38, 13, 12, 142⟩ = true
  exact skewCheck_of_vals hTS_v28 hTR_v28 hPK_z28 hPK_v28 (by decide +kernel)

def sheet56 : Device := ⟨⟨76, 104, 32, 32, 14, 15, 111⟩, 459, 1⟩

private def cML_z56 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_z56 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem hMF_z56 : cFastB 32 32 14 136 32 32 = 285 := by decide +kernel
private theorem hsB_z56 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem hML_z56 : buildCMid 32 32 14 136 (nmin (104 + 1) 32) 0 = cML_z56 := by decide +kernel
private theorem hRL_z56 : buildRInf 1 285 200 1 = rIL_z56 := by decide +kernel
private theorem hPK_z56_0 : pluckerChunk 104 32 32 14 136 1 16 cML_z56 rIL_z56 285 40 128 0 0 = (465326, 2555680) := by decide +kernel
private theorem hPK_z56_1 : pluckerChunk 104 32 32 14 136 1 16 cML_z56 rIL_z56 285 40 88 465326 2555680 = (1176778, 20066027) := by decide +kernel
private theorem hPK_z56_2 : pluckerChunk 104 32 32 14 136 1 16 cML_z56 rIL_z56 285 40 48 1176778 20066027 = (1440118, 35951678) := by decide +kernel
private theorem hPK_z56_3 : pluckerChunk 104 32 32 14 136 1 16 cML_z56 rIL_z56 285 40 8 1440118 35951678 = (1446978, 36567602) := by decide +kernel
private theorem hPK_z56_4 : pluckerChunk 104 32 32 14 136 1 16 cML_z56 rIL_z56 285 8 0 1446978 36567602 = (1446978, 36567602) := by decide +kernel
private theorem hPK_z56 : pluckerUGFast 104 32 32 14 136 1 = (1446978, 36567602) := by
  apply pluckerUGFast_of_chunk hMF_z56 hsB_z56 hML_z56 hRL_z56
  rw [show 32 + 136 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_z56_0]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_z56_1]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_z56_2]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_z56_3]
  exact hPK_z56_4
private def cML_v56 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_v56 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265]
private theorem hMF_v56 : cFastB 32 32 14 136 32 32 = 285 := by decide +kernel
private theorem hsB_v56 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem hML_v56 : buildCMid 32 32 14 136 (nmin (104 + 1) 32) 0 = cML_v56 := by decide +kernel
private theorem hRL_v56 : buildRInf 15 285 200 1 = rIL_v56 := by decide +kernel
private theorem hTS_v56 : triStatsFast 104 32 32 14 = (25365, 1514965, 519685) := by decide +kernel
private theorem hTR_v56_0 : triRankChunk 76 32 32 14 80 25 0 = 407922 := by decide +kernel
private theorem hTR_v56_1 : triRankChunk 76 32 32 14 25 0 407922 = 562655 := by decide +kernel
private theorem hTR_v56 : triRankFastB 76 104 32 32 14 = 562655 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_v56_0]
  exact hTR_v56_1
private theorem hPK_v56_0 : pluckerChunk 104 32 32 14 136 15 16 cML_v56 rIL_v56 285 40 128 0 0 = (385333, 7788105) := by decide +kernel
private theorem hPK_v56_1 : pluckerChunk 104 32 32 14 136 15 16 cML_v56 rIL_v56 285 40 88 385333 7788105 = (864433, 28926505) := by decide +kernel
private theorem hPK_v56_2 : pluckerChunk 104 32 32 14 136 15 16 cML_v56 rIL_v56 285 40 48 864433 28926505 = (936623, 34415925) := by decide +kernel
private theorem hPK_v56_3 : pluckerChunk 104 32 32 14 136 15 16 cML_v56 rIL_v56 285 40 8 936623 34415925 = (936623, 34415925) := by decide +kernel
private theorem hPK_v56_4 : pluckerChunk 104 32 32 14 136 15 16 cML_v56 rIL_v56 285 8 0 936623 34415925 = (936623, 34415925) := by decide +kernel
private theorem hPK_v56 : pluckerUGFast 104 32 32 14 136 15 = (936623, 34415925) := by
  apply pluckerUGFast_of_chunk hMF_v56 hsB_v56 hML_v56 hRL_v56
  rw [show 32 + 136 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_v56_0]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_v56_1]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_v56_2]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_v56_3]
  exact hPK_v56_4

theorem entry56_2031 : proved 2031 2340 sheet56 := by
  change skewCheck 2031 2340 459 1 ⟨76, 104, 32, 32, 14, 15, 111⟩ = true
  exact skewCheck_of_vals hTS_v56 hTR_v56 hPK_z56 hPK_v56 (by decide +kernel)

def sheet84 : Device := ⟨⟨68, 93, 27, 27, 10, 18, 295⟩, 179, 1⟩

private def cML_z84 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_z84 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193]
private theorem hMF_z84 : cFastB 27 27 10 120 27 27 = 198 := by decide +kernel
private theorem hsB_z84 : Nat.sqrt 198 = 14 := by decide +kernel
private theorem hML_z84 : buildCMid 27 27 10 120 (nmin (93 + 1) 27) 0 = cML_z84 := by decide +kernel
private theorem hRL_z84 : buildRInf 1 198 200 1 = rIL_z84 := by decide +kernel
private theorem hPK_z84_0 : pluckerChunk 93 27 27 10 120 1 14 cML_z84 rIL_z84 198 40 107 0 0 = (338273, 2190387) := by decide +kernel
private theorem hPK_z84_1 : pluckerChunk 93 27 27 10 120 1 14 cML_z84 rIL_z84 198 40 67 338273 2190387 = (719348, 13477007) := by decide +kernel
private theorem hPK_z84_2 : pluckerChunk 93 27 27 10 120 1 14 cML_z84 rIL_z84 198 40 27 719348 13477007 = (801967, 18640133) := by decide +kernel
private theorem hPK_z84_3 : pluckerChunk 93 27 27 10 120 1 14 cML_z84 rIL_z84 198 27 0 801967 18640133 = (801967, 18640133) := by decide +kernel
private theorem hPK_z84 : pluckerUGFast 93 27 27 10 120 1 = (801967, 18640133) := by
  apply pluckerUGFast_of_chunk hMF_z84 hsB_z84 hML_z84 hRL_z84
  rw [show 27 + 120 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_z84_0]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_z84_1]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_z84_2]
  exact hPK_z84_3
private def cML_v84 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_v84 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192]
private theorem hMF_v84 : cFastB 27 27 10 120 27 27 = 198 := by decide +kernel
private theorem hsB_v84 : Nat.sqrt 198 = 14 := by decide +kernel
private theorem hML_v84 : buildCMid 27 27 10 120 (nmin (93 + 1) 27) 0 = cML_v84 := by decide +kernel
private theorem hRL_v84 : buildRInf 18 198 200 1 = rIL_v84 := by decide +kernel
private theorem hTS_v84 : triStatsFast 93 27 27 10 = (15939, 845097, 269852) := by decide +kernel
private theorem hTR_v84_0 : triRankChunk 68 27 27 10 80 14 0 = 288408 := by decide +kernel
private theorem hTR_v84_1 : triRankChunk 68 27 27 10 14 0 288408 = 320473 := by decide +kernel
private theorem hTR_v84 : triRankFastB 68 93 27 27 10 = 320473 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_v84_0]
  exact hTR_v84_1
private theorem hPK_v84_0 : pluckerChunk 93 27 27 10 120 18 14 cML_v84 rIL_v84 198 40 107 0 0 = (255301, 6320618) := by decide +kernel
private theorem hPK_v84_1 : pluckerChunk 93 27 27 10 120 18 14 cML_v84 rIL_v84 198 40 67 255301 6320618 = (459860, 16537141) := by decide +kernel
private theorem hPK_v84_2 : pluckerChunk 93 27 27 10 120 18 14 cML_v84 rIL_v84 198 40 27 459860 16537141 = (464621, 16918208) := by decide +kernel
private theorem hPK_v84_3 : pluckerChunk 93 27 27 10 120 18 14 cML_v84 rIL_v84 198 27 0 464621 16918208 = (464621, 16918208) := by decide +kernel
private theorem hPK_v84 : pluckerUGFast 93 27 27 10 120 18 = (464621, 16918208) := by
  apply pluckerUGFast_of_chunk hMF_v84 hsB_v84 hML_v84 hRL_v84
  rw [show 27 + 120 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_v84_0]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_v84_1]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_v84_2]
  exact hPK_v84_3

theorem entry84_2901 : proved 2901 3200 sheet84 := by
  change skewCheck 2901 3200 179 1 ⟨68, 93, 27, 27, 10, 18, 295⟩ = true
  exact skewCheck_of_vals hTS_v84 hTR_v84 hPK_z84 hPK_v84 (by decide +kernel)

def sheet112 : Device := ⟨⟨57, 78, 23, 23, 9, 9, 79⟩, 319, 0⟩

private def cML_z112 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_z112 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144]
private theorem hMF_z112 : cFastB 23 23 9 101 23 23 = 150 := by decide +kernel
private theorem hsB_z112 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem hML_z112 : buildCMid 23 23 9 101 (nmin (78 + 1) 23) 0 = cML_z112 := by decide +kernel
private theorem hRL_z112 : buildRInf 0 150 200 1 = rIL_z112 := by decide +kernel
private theorem hPK_z112_0 : pluckerChunk 78 23 23 9 101 0 12 cML_z112 rIL_z112 150 40 84 0 0 = (234697, 1408948) := by decide +kernel
private theorem hPK_z112_1 : pluckerChunk 78 23 23 9 101 0 12 cML_z112 rIL_z112 150 40 44 234697 1408948 = (434772, 7425086) := by decide +kernel
private theorem hPK_z112_2 : pluckerChunk 78 23 23 9 101 0 12 cML_z112 rIL_z112 150 40 4 434772 7425086 = (450623, 8369412) := by decide +kernel
private theorem hPK_z112_3 : pluckerChunk 78 23 23 9 101 0 12 cML_z112 rIL_z112 150 4 0 450623 8369412 = (450623, 8369412) := by decide +kernel
private theorem hPK_z112 : pluckerUGFast 78 23 23 9 101 0 = (450623, 8369412) := by
  apply pluckerUGFast_of_chunk hMF_z112 hsB_z112 hML_z112 hRL_z112
  rw [show 23 + 101 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_z112_0]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_z112_1]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_z112_2]
  exact hPK_z112_3
private def cML_v112 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_v112 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137]
private theorem hMF_v112 : cFastB 23 23 9 101 23 23 = 150 := by decide +kernel
private theorem hsB_v112 : Nat.sqrt 150 = 12 := by decide +kernel
private theorem hML_v112 : buildCMid 23 23 9 101 (nmin (78 + 1) 23) 0 = cML_v112 := by decide +kernel
private theorem hRL_v112 : buildRInf 9 150 200 1 = rIL_v112 := by decide +kernel
private theorem hTS_v112 : triStatsFast 78 23 23 9 = (10125, 451075, 146825) := by decide +kernel
private theorem hTR_v112_0 : triRankChunk 57 23 23 9 79 0 0 = 170424 := by decide +kernel
private theorem hTR_v112 : triRankFastB 57 78 23 23 9 = 170424 := by
  apply triRankFastB_of_chunk
  exact hTR_v112_0
private theorem hPK_v112_0 : pluckerChunk 78 23 23 9 101 9 12 cML_v112 rIL_v112 150 40 84 0 0 = (191907, 3249119) := by decide +kernel
private theorem hPK_v112_1 : pluckerChunk 78 23 23 9 101 9 12 cML_v112 rIL_v112 150 40 44 191907 3249119 = (304102, 7998983) := by decide +kernel
private theorem hPK_v112_2 : pluckerChunk 78 23 23 9 101 9 12 cML_v112 rIL_v112 150 40 4 304102 7998983 = (304244, 8009428) := by decide +kernel
private theorem hPK_v112_3 : pluckerChunk 78 23 23 9 101 9 12 cML_v112 rIL_v112 150 4 0 304244 8009428 = (304244, 8009428) := by decide +kernel
private theorem hPK_v112 : pluckerUGFast 78 23 23 9 101 9 = (304244, 8009428) := by
  apply pluckerUGFast_of_chunk hMF_v112 hsB_v112 hML_v112 hRL_v112
  rw [show 23 + 101 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_v112_0]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_v112_1]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_v112_2]
  exact hPK_v112_3

theorem entry112_2751 : proved 2751 2900 sheet112 := by
  change skewCheck 2751 2900 319 0 ⟨57, 78, 23, 23, 9, 9, 79⟩ = true
  exact skewCheck_of_vals hTS_v112 hTR_v112 hPK_z112 hPK_v112 (by decide +kernel)

def sheet140 : Device := ⟨⟨50, 68, 20, 20, 8, 3, 106⟩, 319, 0⟩

private def cML_z140 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_z140 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem hMF_z140 : cFastB 20 20 8 88 20 20 = 117 := by decide +kernel
private theorem hsB_z140 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem hML_z140 : buildCMid 20 20 8 88 (nmin (68 + 1) 20) 0 = cML_z140 := by decide +kernel
private theorem hRL_z140 : buildRInf 0 117 200 1 = rIL_z140 := by decide +kernel
private theorem hPK_z140_0 : pluckerChunk 68 20 20 8 88 0 10 cML_z140 rIL_z140 117 40 68 0 0 = (165830, 1134208) := by decide +kernel
private theorem hPK_z140_1 : pluckerChunk 68 20 20 8 88 0 10 cML_z140 rIL_z140 117 40 28 165830 1134208 = (266791, 4300201) := by decide +kernel
private theorem hPK_z140_2 : pluckerChunk 68 20 20 8 88 0 10 cML_z140 rIL_z140 117 28 0 266791 4300201 = (267837, 4362767) := by decide +kernel
private theorem hPK_z140 : pluckerUGFast 68 20 20 8 88 0 = (267837, 4362767) := by
  apply pluckerUGFast_of_chunk hMF_z140 hsB_z140 hML_z140 hRL_z140
  rw [show 20 + 88 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_z140_0]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_z140_1]
  exact hPK_z140_2
private def cML_v140 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_v140 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114]
private theorem hMF_v140 : cFastB 20 20 8 88 20 20 = 117 := by decide +kernel
private theorem hsB_v140 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem hML_v140 : buildCMid 20 20 8 88 (nmin (68 + 1) 20) 0 = cML_v140 := by decide +kernel
private theorem hRL_v140 : buildRInf 3 117 200 1 = rIL_v140 := by decide +kernel
private theorem hTS_v140 : triStatsFast 68 20 20 8 = (6903, 268008, 87144) := by decide +kernel
private theorem hTR_v140_0 : triRankChunk 50 20 20 8 69 0 0 = 103004 := by decide +kernel
private theorem hTR_v140 : triRankFastB 50 68 20 20 8 = 103004 := by
  apply triRankFastB_of_chunk
  exact hTR_v140_0
private theorem hPK_v140_0 : pluckerChunk 68 20 20 8 88 3 10 cML_v140 rIL_v140 117 40 68 0 0 = (151075, 1685764) := by decide +kernel
private theorem hPK_v140_1 : pluckerChunk 68 20 20 8 88 3 10 cML_v140 rIL_v140 117 40 28 151075 1685764 = (223744, 4307297) := by decide +kernel
private theorem hPK_v140_2 : pluckerChunk 68 20 20 8 88 3 10 cML_v140 rIL_v140 117 28 0 223744 4307297 = (223747, 4307499) := by decide +kernel
private theorem hPK_v140 : pluckerUGFast 68 20 20 8 88 3 = (223747, 4307499) := by
  apply pluckerUGFast_of_chunk hMF_v140 hsB_v140 hML_v140 hRL_v140
  rw [show 20 + 88 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_v140_0]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_v140_1]
  exact hPK_v140_2

theorem entry140_2031 : proved 2031 2340 sheet140 := by
  change skewCheck 2031 2340 319 0 ⟨50, 68, 20, 20, 8, 3, 106⟩ = true
  exact skewCheck_of_vals hTS_v140 hTR_v140 hPK_z140 hPK_v140 (by decide +kernel)

def sheet168 : Device := ⟨⟨42, 57, 17, 17, 7, 3, 82⟩, 319, 0⟩

private def cML_z168 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_z168 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem hMF_z168 : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem hsB_z168 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_z168 : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_z168 := by decide +kernel
private theorem hRL_z168 : buildRInf 0 88 200 1 = rIL_z168 := by decide +kernel
private theorem hPK_z168_0 : pluckerChunk 57 17 17 7 74 0 9 cML_z168 rIL_z168 88 40 51 0 0 = (105270, 817284) := by decide +kernel
private theorem hPK_z168_1 : pluckerChunk 57 17 17 7 74 0 9 cML_z168 rIL_z168 88 40 11 105270 817284 = (141940, 1945571) := by decide +kernel
private theorem hPK_z168_2 : pluckerChunk 57 17 17 7 74 0 9 cML_z168 rIL_z168 88 11 0 141940 1945571 = (141940, 1945571) := by decide +kernel
private theorem hPK_z168 : pluckerUGFast 57 17 17 7 74 0 = (141940, 1945571) := by
  apply pluckerUGFast_of_chunk hMF_z168 hsB_z168 hML_z168 hRL_z168
  rw [show 17 + 74 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z168_0]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z168_1]
  exact hPK_z168_2
private def cML_v168 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_v168 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82]
private theorem hMF_v168 : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem hsB_v168 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_v168 : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_v168 := by decide +kernel
private theorem hRL_v168 : buildRInf 3 88 200 1 = rIL_v168 := by decide +kernel
private theorem hTS_v168 : triStatsFast 57 17 17 7 = (4356, 141988, 46772) := by decide +kernel
private theorem hTR_v168_0 : triRankChunk 42 17 17 7 58 0 0 = 54795 := by decide +kernel
private theorem hTR_v168 : triRankFastB 42 57 17 17 7 = 54795 := by
  apply triRankFastB_of_chunk
  exact hTR_v168_0
private theorem hPK_v168_0 : pluckerChunk 57 17 17 7 74 3 9 cML_v168 rIL_v168 88 40 51 0 0 = (92860, 1123495) := by decide +kernel
private theorem hPK_v168_1 : pluckerChunk 57 17 17 7 74 3 9 cML_v168 rIL_v168 88 40 11 92860 1123495 = (115402, 1913895) := by decide +kernel
private theorem hPK_v168_2 : pluckerChunk 57 17 17 7 74 3 9 cML_v168 rIL_v168 88 11 0 115402 1913895 = (115402, 1913895) := by decide +kernel
private theorem hPK_v168 : pluckerUGFast 57 17 17 7 74 3 = (115402, 1913895) := by
  apply pluckerUGFast_of_chunk hMF_v168 hsB_v168 hML_v168 hRL_v168
  rw [show 17 + 74 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v168_0]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v168_1]
  exact hPK_v168_2

theorem entry168_2601 : proved 2601 2750 sheet168 := by
  change skewCheck 2601 2750 319 0 ⟨42, 57, 17, 17, 7, 3, 82⟩ = true
  exact skewCheck_of_vals hTS_v168 hTR_v168 hPK_z168 hPK_v168 (by decide +kernel)

def sheet196 : Device := ⟨⟨35, 48, 13, 13, 5, 0, 155⟩, 319, 0⟩

private def cML_z196 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_z196 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_z196 : cFastB 13 13 5 61 13 13 = 54 := by decide +kernel
private theorem hsB_z196 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_z196 : buildCMid 13 13 5 61 (nmin (48 + 1) 13) 0 = cML_z196 := by decide +kernel
private theorem hRL_z196 : buildRInf 0 54 200 1 = rIL_z196 := by decide +kernel
private theorem hPK_z196_0 : pluckerChunk 48 13 13 5 61 0 7 cML_z196 rIL_z196 54 40 34 0 0 = (54273, 494064) := by decide +kernel
private theorem hPK_z196_1 : pluckerChunk 48 13 13 5 61 0 7 cML_z196 rIL_z196 54 34 0 54273 494064 = (62239, 745707) := by decide +kernel
private theorem hPK_z196 : pluckerUGFast 48 13 13 5 61 0 = (62239, 745707) := by
  apply pluckerUGFast_of_chunk hMF_z196 hsB_z196 hML_z196 hRL_z196
  rw [show 13 + 61 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_z196_0]
  exact hPK_z196_1
private def cML_v196 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_v196 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_v196 : cFastB 13 13 5 61 13 13 = 54 := by decide +kernel
private theorem hsB_v196 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_v196 : buildCMid 13 13 5 61 (nmin (48 + 1) 13) 0 = cML_v196 := by decide +kernel
private theorem hRL_v196 : buildRInf 0 54 200 1 = rIL_v196 := by decide +kernel
private theorem hTS_v196 : triStatsFast 48 13 13 5 = (2295, 62280, 18650) := by decide +kernel
private theorem hTR_v196_0 : triRankChunk 35 13 13 5 49 0 0 = 24204 := by decide +kernel
private theorem hTR_v196 : triRankFastB 35 48 13 13 5 = 24204 := by
  apply triRankFastB_of_chunk
  exact hTR_v196_0
private theorem hPK_v196_0 : pluckerChunk 48 13 13 5 61 0 7 cML_v196 rIL_v196 54 40 34 0 0 = (54273, 494064) := by decide +kernel
private theorem hPK_v196_1 : pluckerChunk 48 13 13 5 61 0 7 cML_v196 rIL_v196 54 34 0 54273 494064 = (62239, 745707) := by decide +kernel
private theorem hPK_v196 : pluckerUGFast 48 13 13 5 61 0 = (62239, 745707) := by
  apply pluckerUGFast_of_chunk hMF_v196 hsB_v196 hML_v196 hRL_v196
  rw [show 13 + 61 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_v196_0]
  exact hPK_v196_1

theorem entry196_2341 : proved 2341 2600 sheet196 := by
  change skewCheck 2341 2600 319 0 ⟨35, 48, 13, 13, 5, 0, 155⟩ = true
  exact skewCheck_of_vals hTS_v196 hTR_v196 hPK_z196 hPK_v196 (by decide +kernel)

def sheet224 : Device := ⟨⟨30, 41, 12, 12, 5, 1, 71⟩, 319, 0⟩

private def cML_z224 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_z224 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_z224 : cFastB 12 12 5 53 12 12 = 48 := by decide +kernel
private theorem hsB_z224 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem hML_z224 : buildCMid 12 12 5 53 (nmin (41 + 1) 12) 0 = cML_z224 := by decide +kernel
private theorem hRL_z224 : buildRInf 0 48 200 1 = rIL_z224 := by decide +kernel
private theorem hPK_z224_0 : pluckerChunk 41 12 12 5 53 0 6 cML_z224 rIL_z224 48 40 25 0 0 = (38102, 338697) := by decide +kernel
private theorem hPK_z224_1 : pluckerChunk 41 12 12 5 53 0 6 cML_z224 rIL_z224 48 25 0 38102 338697 = (40412, 408578) := by decide +kernel
private theorem hPK_z224 : pluckerUGFast 41 12 12 5 53 0 = (40412, 408578) := by
  apply pluckerUGFast_of_chunk hMF_z224 hsB_z224 hML_z224 hRL_z224
  rw [show 12 + 53 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_z224_0]
  exact hPK_z224_1
private def cML_v224 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_v224 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46]
private theorem hMF_v224 : cFastB 12 12 5 53 12 12 = 48 := by decide +kernel
private theorem hsB_v224 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem hML_v224 : buildCMid 12 12 5 53 (nmin (41 + 1) 12) 0 = cML_v224 := by decide +kernel
private theorem hRL_v224 : buildRInf 1 48 200 1 = rIL_v224 := by decide +kernel
private theorem hTS_v224 : triStatsFast 41 12 12 5 = (1728, 40412, 13036) := by decide +kernel
private theorem hTR_v224_0 : triRankChunk 30 12 12 5 42 0 0 = 15555 := by decide +kernel
private theorem hTR_v224 : triRankFastB 30 41 12 12 5 = 15555 := by
  apply triRankFastB_of_chunk
  exact hTR_v224_0
private theorem hPK_v224_0 : pluckerChunk 41 12 12 5 53 1 6 cML_v224 rIL_v224 48 40 25 0 0 = (35132, 362023) := by decide +kernel
private theorem hPK_v224_1 : pluckerChunk 41 12 12 5 53 1 6 cML_v224 rIL_v224 48 25 0 35132 362023 = (36509, 406013) := by decide +kernel
private theorem hPK_v224 : pluckerUGFast 41 12 12 5 53 1 = (36509, 406013) := by
  apply pluckerUGFast_of_chunk hMF_v224 hsB_v224 hML_v224 hRL_v224
  rw [show 12 + 53 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_v224_0]
  exact hPK_v224_1

theorem entry224_3201 : proved 3201 3429 sheet224 := by
  change skewCheck 3201 3429 319 0 ⟨30, 41, 12, 12, 5, 1, 71⟩ = true
  exact skewCheck_of_vals hTS_v224 hTR_v224 hPK_z224 hPK_v224 (by decide +kernel)


end Koala7039.Projection.Cases
