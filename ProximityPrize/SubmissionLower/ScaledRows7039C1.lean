import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet1 : Device := ⟨⟨153, 209, 62, 62, 23, 42, 379⟩, 8500000, 23⟩

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 684, 707, 729, 750, 770, 789, 807, 824, 840, 855, 869, 882, 894, 905, 915, 924, 932, 939, 945, 950, 954, 957, 959]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853, 894, 936]
private theorem hMF_z1 : cFastB 62 62 23 271 62 62 = 960 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 960 = 30 := by decide +kernel
private theorem hML_z1 : buildCMid 62 62 23 271 (nmin (209 + 1) 62) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 23 960 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 209 62 62 23 271 23 30 cML_z1 rIL_z1 960 40 293 0 0 = (1002351, 27075711) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 209 62 62 23 271 23 30 cML_z1 rIL_z1 960 40 253 1002351 27075711 = (5731964, 193014992) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 209 62 62 23 271 23 30 cML_z1 rIL_z1 960 40 213 5731964 193014992 = (9965124, 480942352) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 209 62 62 23 271 23 30 cML_z1 rIL_z1 960 40 173 9965124 480942352 = (12662284, 771138512) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 209 62 62 23 271 23 30 cML_z1 rIL_z1 960 40 133 12662284 771138512 = (13825845, 941085523) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 209 62 62 23 271 23 30 cML_z1 rIL_z1 960 40 93 13825845 941085523 = (13911361, 956505056) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 209 62 62 23 271 23 30 cML_z1 rIL_z1 960 40 53 13911361 956505056 = (13911361, 956505056) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 209 62 62 23 271 23 30 cML_z1 rIL_z1 960 40 13 13911361 956505056 = (13911361, 956505056) := by decide +kernel
private theorem hPK_z1_8 : pluckerChunk 209 62 62 23 271 23 30 cML_z1 rIL_z1 960 13 0 13911361 956505056 = (13911361, 956505056) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 209 62 62 23 271 23 = (13911361, 956505056) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 62 + 271 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_7]
  exact hPK_z1_8
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 684, 707, 729, 750, 770, 789, 807, 824, 840, 855, 869, 882, 894, 905, 915, 924, 932, 939, 945, 950, 954, 957, 959]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem hMF_v1 : cFastB 62 62 23 271 62 62 = 960 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 960 = 30 := by decide +kernel
private theorem hML_v1 : buildCMid 62 62 23 271 (nmin (209 + 1) 62) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 42 960 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 209 62 62 23 = (171840, 20533840, 6717580) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 153 62 62 23 80 130 0 = 640698 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 153 62 62 23 80 50 640698 = 5517470 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 153 62 62 23 50 0 5517470 = 7702041 := by decide +kernel
private theorem hTR_v1 : triRankFastB 153 209 62 62 23 = 7702041 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 209 62 62 23 271 42 30 cML_v1 rIL_v1 960 40 293 0 0 = (889301, 40923139) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 209 62 62 23 271 42 30 cML_v1 rIL_v1 960 40 253 889301 40923139 = (4998963, 263794948) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 209 62 62 23 271 42 30 cML_v1 rIL_v1 960 40 213 4998963 263794948 = (8487483, 568308108) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 209 62 62 23 271 42 30 cML_v1 rIL_v1 960 40 173 8487483 568308108 = (10440003, 815518868) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 209 62 62 23 271 42 30 cML_v1 rIL_v1 960 40 133 10440003 815518868 = (10930643, 895436914) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 209 62 62 23 271 42 30 cML_v1 rIL_v1 960 40 93 10930643 895436914 = (10930818, 895472571) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 209 62 62 23 271 42 30 cML_v1 rIL_v1 960 40 53 10930818 895472571 = (10930818, 895472571) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 209 62 62 23 271 42 30 cML_v1 rIL_v1 960 40 13 10930818 895472571 = (10930818, 895472571) := by decide +kernel
private theorem hPK_v1_8 : pluckerChunk 209 62 62 23 271 42 30 cML_v1 rIL_v1 960 13 0 10930818 895472571 = (10930818, 895472571) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 209 62 62 23 271 42 = (10930818, 895472571) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 62 + 271 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_7]
  exact hPK_v1_8

theorem entry1_2031 : proved 2031 2340 sheet1 := by
  change skewCheck 2031 2340 8500000 23 ⟨153, 209, 62, 62, 23, 42, 379⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

def sheet29 : Device := ⟨⟨95, 130, 38, 38, 13, 13, 139⟩, 8500000, 13⟩

private def cML_z29 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 273, 286, 298, 309, 319, 328, 336, 343, 349, 354, 358, 361, 363]
private def rIL_z29 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352]
private theorem hMF_z29 : cFastB 38 38 13 168 38 38 = 364 := by decide +kernel
private theorem hsB_z29 : Nat.sqrt 364 = 19 := by decide +kernel
private theorem hML_z29 : buildCMid 38 38 13 168 (nmin (130 + 1) 38) 0 = cML_z29 := by decide +kernel
private theorem hRL_z29 : buildRInf 13 364 200 1 = rIL_z29 := by decide +kernel
private theorem hPK_z29_0 : pluckerChunk 130 38 38 13 168 13 19 cML_z29 rIL_z29 364 40 166 0 0 = (569420, 9874562) := by decide +kernel
private theorem hPK_z29_1 : pluckerChunk 130 38 38 13 168 13 19 cML_z29 rIL_z29 364 40 126 569420 9874562 = (1618083, 50163391) := by decide +kernel
private theorem hPK_z29_2 : pluckerChunk 130 38 38 13 168 13 19 cML_z29 rIL_z29 364 40 86 1618083 50163391 = (2084528, 85821599) := by decide +kernel
private theorem hPK_z29_3 : pluckerChunk 130 38 38 13 168 13 19 cML_z29 rIL_z29 364 40 46 2084528 85821599 = (2116503, 89271115) := by decide +kernel
private theorem hPK_z29_4 : pluckerChunk 130 38 38 13 168 13 19 cML_z29 rIL_z29 364 40 6 2116503 89271115 = (2116503, 89271115) := by decide +kernel
private theorem hPK_z29_5 : pluckerChunk 130 38 38 13 168 13 19 cML_z29 rIL_z29 364 6 0 2116503 89271115 = (2116503, 89271115) := by decide +kernel
private theorem hPK_z29 : pluckerUGFast 130 38 38 13 168 13 = (2116503, 89271115) := by
  apply pluckerUGFast_of_chunk hMF_z29 hsB_z29 hML_z29 hRL_z29
  rw [show 38 + 168 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_z29_0]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_z29_1]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_z29_2]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_z29_3]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_z29_4]
  exact hPK_z29_5
private def cML_v29 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 273, 286, 298, 309, 319, 328, 336, 343, 349, 354, 358, 361, 363]
private def rIL_v29 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352]
private theorem hMF_v29 : cFastB 38 38 13 168 38 38 = 364 := by decide +kernel
private theorem hsB_v29 : Nat.sqrt 364 = 19 := by decide +kernel
private theorem hML_v29 : buildCMid 38 38 13 168 (nmin (130 + 1) 38) 0 = cML_v29 := by decide +kernel
private theorem hRL_v29 : buildRInf 13 364 200 1 = rIL_v29 := by decide +kernel
private theorem hTS_v29 : triStatsFast 130 38 38 13 = (40768, 3024021, 962234) := by decide +kernel
private theorem hTR_v29_0 : triRankChunk 95 38 38 13 80 51 0 = 421781 := by decide +kernel
private theorem hTR_v29_1 : triRankChunk 95 38 38 13 51 0 421781 = 1139680 := by decide +kernel
private theorem hTR_v29 : triRankFastB 95 130 38 38 13 = 1139680 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_v29_0]
  exact hTR_v29_1
private theorem hPK_v29_0 : pluckerChunk 130 38 38 13 168 13 19 cML_v29 rIL_v29 364 40 166 0 0 = (569420, 9874562) := by decide +kernel
private theorem hPK_v29_1 : pluckerChunk 130 38 38 13 168 13 19 cML_v29 rIL_v29 364 40 126 569420 9874562 = (1618083, 50163391) := by decide +kernel
private theorem hPK_v29_2 : pluckerChunk 130 38 38 13 168 13 19 cML_v29 rIL_v29 364 40 86 1618083 50163391 = (2084528, 85821599) := by decide +kernel
private theorem hPK_v29_3 : pluckerChunk 130 38 38 13 168 13 19 cML_v29 rIL_v29 364 40 46 2084528 85821599 = (2116503, 89271115) := by decide +kernel
private theorem hPK_v29_4 : pluckerChunk 130 38 38 13 168 13 19 cML_v29 rIL_v29 364 40 6 2116503 89271115 = (2116503, 89271115) := by decide +kernel
private theorem hPK_v29_5 : pluckerChunk 130 38 38 13 168 13 19 cML_v29 rIL_v29 364 6 0 2116503 89271115 = (2116503, 89271115) := by decide +kernel
private theorem hPK_v29 : pluckerUGFast 130 38 38 13 168 13 = (2116503, 89271115) := by
  apply pluckerUGFast_of_chunk hMF_v29 hsB_v29 hML_v29 hRL_v29
  rw [show 38 + 168 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_v29_0]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_v29_1]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_v29_2]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_v29_3]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_v29_4]
  exact hPK_v29_5

theorem entry29_3201 : proved 3201 3429 sheet29 := by
  change skewCheck 3201 3429 8500000 13 ⟨95, 130, 38, 38, 13, 13, 139⟩ = true
  exact skewCheck_of_vals hTS_v29 hTR_v29 hPK_z29 hPK_v29 (by decide +kernel)

def sheet57 : Device := ⟨⟨76, 104, 32, 32, 14, 10, 109⟩, 269, 2⟩

private def cML_z57 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_z57 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280]
private theorem hMF_z57 : cFastB 32 32 14 136 32 32 = 285 := by decide +kernel
private theorem hsB_z57 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem hML_z57 : buildCMid 32 32 14 136 (nmin (104 + 1) 32) 0 = cML_z57 := by decide +kernel
private theorem hRL_z57 : buildRInf 2 285 200 1 = rIL_z57 := by decide +kernel
private theorem hPK_z57_0 : pluckerChunk 104 32 32 14 136 2 16 cML_z57 rIL_z57 285 40 128 0 0 = (459377, 3023951) := by decide +kernel
private theorem hPK_z57_1 : pluckerChunk 104 32 32 14 136 2 16 cML_z57 rIL_z57 285 40 88 459377 3023951 = (1145472, 21353553) := by decide +kernel
private theorem hPK_z57_2 : pluckerChunk 104 32 32 14 136 2 16 cML_z57 rIL_z57 285 40 48 1145472 21353553 = (1382993, 36143973) := by decide +kernel
private theorem hPK_z57_3 : pluckerChunk 104 32 32 14 136 2 16 cML_z57 rIL_z57 285 40 8 1382993 36143973 = (1386768, 36491188) := by decide +kernel
private theorem hPK_z57_4 : pluckerChunk 104 32 32 14 136 2 16 cML_z57 rIL_z57 285 8 0 1386768 36491188 = (1386768, 36491188) := by decide +kernel
private theorem hPK_z57 : pluckerUGFast 104 32 32 14 136 2 = (1386768, 36491188) := by
  apply pluckerUGFast_of_chunk hMF_z57 hsB_z57 hML_z57 hRL_z57
  rw [show 32 + 136 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_z57_0]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_z57_1]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_z57_2]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_z57_3]
  exact hPK_z57_4
private def cML_v57 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_v57 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276]
private theorem hMF_v57 : cFastB 32 32 14 136 32 32 = 285 := by decide +kernel
private theorem hsB_v57 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem hML_v57 : buildCMid 32 32 14 136 (nmin (104 + 1) 32) 0 = cML_v57 := by decide +kernel
private theorem hRL_v57 : buildRInf 10 285 200 1 = rIL_v57 := by decide +kernel
private theorem hTS_v57 : triStatsFast 104 32 32 14 = (25365, 1514965, 519685) := by decide +kernel
private theorem hTR_v57_0 : triRankChunk 76 32 32 14 80 25 0 = 407922 := by decide +kernel
private theorem hTR_v57_1 : triRankChunk 76 32 32 14 25 0 407922 = 562655 := by decide +kernel
private theorem hTR_v57 : triRankFastB 76 104 32 32 14 = 562655 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_v57_0]
  exact hTR_v57_1
private theorem hPK_v57_0 : pluckerChunk 104 32 32 14 136 10 16 cML_v57 rIL_v57 285 40 128 0 0 = (413051, 6236030) := by decide +kernel
private theorem hPK_v57_1 : pluckerChunk 104 32 32 14 136 10 16 cML_v57 rIL_v57 285 40 88 413051 6236030 = (955106, 27311852) := by decide +kernel
private theorem hPK_v57_2 : pluckerChunk 104 32 32 14 136 10 16 cML_v57 rIL_v57 285 40 48 955106 27311852 = (1067006, 35368507) := by decide +kernel
private theorem hPK_v57_3 : pluckerChunk 104 32 32 14 136 10 16 cML_v57 rIL_v57 285 40 8 1067006 35368507 = (1067006, 35368507) := by decide +kernel
private theorem hPK_v57_4 : pluckerChunk 104 32 32 14 136 10 16 cML_v57 rIL_v57 285 8 0 1067006 35368507 = (1067006, 35368507) := by decide +kernel
private theorem hPK_v57 : pluckerUGFast 104 32 32 14 136 10 = (1067006, 35368507) := by
  apply pluckerUGFast_of_chunk hMF_v57 hsB_v57 hML_v57 hRL_v57
  rw [show 32 + 136 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_v57_0]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_v57_1]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_v57_2]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_v57_3]
  exact hPK_v57_4

theorem entry57_2031 : proved 2031 2340 sheet57 := by
  change skewCheck 2031 2340 269 2 ⟨76, 104, 32, 32, 14, 10, 109⟩ = true
  exact skewCheck_of_vals hTS_v57 hTR_v57 hPK_z57 hPK_v57 (by decide +kernel)

def sheet85 : Device := ⟨⟨68, 93, 27, 27, 9, 4, 129⟩, 8500000, 9⟩

private def cML_z85 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 145, 154, 162, 169, 175, 180, 184, 187, 189]
private def rIL_z85 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189]
private theorem hMF_z85 : cFastB 27 27 9 120 27 27 = 190 := by decide +kernel
private theorem hsB_z85 : Nat.sqrt 190 = 13 := by decide +kernel
private theorem hML_z85 : buildCMid 27 27 9 120 (nmin (93 + 1) 27) 0 = cML_z85 := by decide +kernel
private theorem hRL_z85 : buildRInf 9 190 200 1 = rIL_z85 := by decide +kernel
private theorem hPK_z85_0 : pluckerChunk 93 27 27 9 120 9 13 cML_z85 rIL_z85 190 40 107 0 0 = (287129, 4535840) := by decide +kernel
private theorem hPK_z85_1 : pluckerChunk 93 27 27 9 120 9 13 cML_z85 rIL_z85 190 40 67 287129 4535840 = (552249, 15699180) := by decide +kernel
private theorem hPK_z85_2 : pluckerChunk 93 27 27 9 120 9 13 cML_z85 rIL_z85 190 40 27 552249 15699180 = (574836, 17337182) := by decide +kernel
private theorem hPK_z85_3 : pluckerChunk 93 27 27 9 120 9 13 cML_z85 rIL_z85 190 27 0 574836 17337182 = (574836, 17337182) := by decide +kernel
private theorem hPK_z85 : pluckerUGFast 93 27 27 9 120 9 = (574836, 17337182) := by
  apply pluckerUGFast_of_chunk hMF_z85 hsB_z85 hML_z85 hRL_z85
  rw [show 27 + 120 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_z85_0]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_z85_1]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_z85_2]
  exact hPK_z85_3
private def cML_v85 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 145, 154, 162, 169, 175, 180, 184, 187, 189]
private def rIL_v85 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem hMF_v85 : cFastB 27 27 9 120 27 27 = 190 := by decide +kernel
private theorem hsB_v85 : Nat.sqrt 190 = 13 := by decide +kernel
private theorem hML_v85 : buildCMid 27 27 9 120 (nmin (93 + 1) 27) 0 = cML_v85 := by decide +kernel
private theorem hRL_v85 : buildRInf 4 190 200 1 = rIL_v85 := by decide +kernel
private theorem hTS_v85 : triStatsFast 93 27 27 9 = (15295, 810825, 254760) := by decide +kernel
private theorem hTR_v85_0 : triRankChunk 68 27 27 9 80 14 0 = 276324 := by decide +kernel
private theorem hTR_v85_1 : triRankChunk 68 27 27 9 14 0 276324 = 307829 := by decide +kernel
private theorem hTR_v85 : triRankFastB 68 93 27 27 9 = 307829 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_v85_0]
  exact hTR_v85_1
private theorem hPK_v85_0 : pluckerChunk 93 27 27 9 120 4 13 cML_v85 rIL_v85 190 40 107 0 0 = (311575, 3199096) := by decide +kernel
private theorem hPK_v85_1 : pluckerChunk 93 27 27 9 120 4 13 cML_v85 rIL_v85 190 40 67 311575 3199096 = (628770, 14521638) := by decide +kernel
private theorem hPK_v85_2 : pluckerChunk 93 27 27 9 120 4 13 cML_v85 rIL_v85 190 40 27 628770 14521638 = (676265, 17715557) := by decide +kernel
private theorem hPK_v85_3 : pluckerChunk 93 27 27 9 120 4 13 cML_v85 rIL_v85 190 27 0 676265 17715557 = (676265, 17715557) := by decide +kernel
private theorem hPK_v85 : pluckerUGFast 93 27 27 9 120 4 = (676265, 17715557) := by
  apply pluckerUGFast_of_chunk hMF_v85 hsB_v85 hML_v85 hRL_v85
  rw [show 27 + 120 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_v85_0]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_v85_1]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_v85_2]
  exact hPK_v85_3

theorem entry85_2601 : proved 2601 2750 sheet85 := by
  change skewCheck 2601 2750 8500000 9 ⟨68, 93, 27, 27, 9, 4, 129⟩ = true
  exact skewCheck_of_vals hTS_v85 hTR_v85 hPK_z85 hPK_v85 (by decide +kernel)

def sheet113 : Device := ⟨⟨57, 78, 24, 24, 10, 5, 83⟩, 319, 0⟩

private def cML_z113 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_z113 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156]
private theorem hMF_z113 : cFastB 24 24 10 102 24 24 = 165 := by decide +kernel
private theorem hsB_z113 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem hML_z113 : buildCMid 24 24 10 102 (nmin (78 + 1) 24) 0 = cML_z113 := by decide +kernel
private theorem hRL_z113 : buildRInf 0 165 200 1 = rIL_z113 := by decide +kernel
private theorem hPK_z113_0 : pluckerChunk 78 24 24 10 102 0 12 cML_z113 rIL_z113 165 40 86 0 0 = (250150, 1423326) := by decide +kernel
private theorem hPK_z113_1 : pluckerChunk 78 24 24 10 102 0 12 cML_z113 rIL_z113 165 40 46 250150 1423326 = (475401, 7926703) := by decide +kernel
private theorem hPK_z113_2 : pluckerChunk 78 24 24 10 102 0 12 cML_z113 rIL_z113 165 40 6 475401 7926703 = (494915, 9068902) := by decide +kernel
private theorem hPK_z113_3 : pluckerChunk 78 24 24 10 102 0 12 cML_z113 rIL_z113 165 6 0 494915 9068902 = (494915, 9068902) := by decide +kernel
private theorem hPK_z113 : pluckerUGFast 78 24 24 10 102 0 = (494915, 9068902) := by
  apply pluckerUGFast_of_chunk hMF_z113 hsB_z113 hML_z113 hRL_z113
  rw [show 24 + 102 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_z113_0]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_z113_1]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_z113_2]
  exact hPK_z113_3
private def cML_v113 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_v113 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151]
private theorem hMF_v113 : cFastB 24 24 10 102 24 24 = 165 := by decide +kernel
private theorem hsB_v113 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem hML_v113 : buildCMid 24 24 10 102 (nmin (78 + 1) 24) 0 = cML_v113 := by decide +kernel
private theorem hRL_v113 : buildRInf 5 165 200 1 = rIL_v113 := by decide +kernel
private theorem hTS_v113 : triStatsFast 78 24 24 10 = (11055, 495110, 168465) := by decide +kernel
private theorem hTR_v113_0 : triRankChunk 57 24 24 10 79 0 0 = 184686 := by decide +kernel
private theorem hTR_v113 : triRankFastB 57 78 24 24 10 = 184686 := by
  apply triRankFastB_of_chunk
  exact hTR_v113_0
private theorem hPK_v113_0 : pluckerChunk 78 24 24 10 102 5 12 cML_v113 rIL_v113 165 40 86 0 0 = (223147, 2705578) := by decide +kernel
private theorem hPK_v113_1 : pluckerChunk 78 24 24 10 102 5 12 cML_v113 rIL_v113 165 40 46 223147 2705578 = (382397, 8686966) := by decide +kernel
private theorem hPK_v113_2 : pluckerChunk 78 24 24 10 102 5 12 cML_v113 rIL_v113 165 40 6 382397 8686966 = (385277, 8879639) := by decide +kernel
private theorem hPK_v113_3 : pluckerChunk 78 24 24 10 102 5 12 cML_v113 rIL_v113 165 6 0 385277 8879639 = (385277, 8879639) := by decide +kernel
private theorem hPK_v113 : pluckerUGFast 78 24 24 10 102 5 = (385277, 8879639) := by
  apply pluckerUGFast_of_chunk hMF_v113 hsB_v113 hML_v113 hRL_v113
  rw [show 24 + 102 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_v113_0]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_v113_1]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_v113_2]
  exact hPK_v113_3

theorem entry113_2031 : proved 2031 2340 sheet113 := by
  change skewCheck 2031 2340 319 0 ⟨57, 78, 24, 24, 10, 5, 83⟩ = true
  exact skewCheck_of_vals hTS_v113 hTR_v113 hPK_z113 hPK_v113 (by decide +kernel)

def sheet141 : Device := ⟨⟨50, 68, 21, 21, 9, 2, 98⟩, 139, 0⟩

private def cML_z141 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_z141 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem hMF_z141 : cFastB 21 21 9 89 21 21 = 130 := by decide +kernel
private theorem hsB_z141 : Nat.sqrt 130 = 11 := by decide +kernel
private theorem hML_z141 : buildCMid 21 21 9 89 (nmin (68 + 1) 21) 0 = cML_z141 := by decide +kernel
private theorem hRL_z141 : buildRInf 0 130 200 1 = rIL_z141 := by decide +kernel
private theorem hPK_z141_0 : pluckerChunk 68 21 21 9 89 0 11 cML_z141 rIL_z141 130 40 70 0 0 = (179258, 1157111) := by decide +kernel
private theorem hPK_z141_1 : pluckerChunk 68 21 21 9 89 0 11 cML_z141 rIL_z141 130 40 30 179258 1157111 = (295398, 4671037) := by decide +kernel
private theorem hPK_z141_2 : pluckerChunk 68 21 21 9 89 0 11 cML_z141 rIL_z141 130 30 0 295398 4671037 = (296993, 4764680) := by decide +kernel
private theorem hPK_z141 : pluckerUGFast 68 21 21 9 89 0 = (296993, 4764680) := by
  apply pluckerUGFast_of_chunk hMF_z141 hsB_z141 hML_z141 hRL_z141
  rw [show 21 + 89 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_z141_0]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_z141_1]
  exact hPK_z141_2
private def cML_v141 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_v141 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem hMF_v141 : cFastB 21 21 9 89 21 21 = 130 := by decide +kernel
private theorem hsB_v141 : Nat.sqrt 130 = 11 := by decide +kernel
private theorem hML_v141 : buildCMid 21 21 9 89 (nmin (68 + 1) 21) 0 = cML_v141 := by decide +kernel
private theorem hRL_v141 : buildRInf 2 130 200 1 = rIL_v141 := by decide +kernel
private theorem hTS_v141 : triStatsFast 68 21 21 9 = (7605, 297050, 101530) := by decide +kernel
private theorem hTR_v141_0 : triRankChunk 50 21 21 9 69 0 0 = 112531 := by decide +kernel
private theorem hTR_v141 : triRankFastB 50 68 21 21 9 = 112531 := by
  apply triRankFastB_of_chunk
  exact hTR_v141_0
private theorem hPK_v141_0 : pluckerChunk 68 21 21 9 89 2 11 cML_v141 rIL_v141 130 40 70 0 0 = (168497, 1579542) := by decide +kernel
private theorem hPK_v141_1 : pluckerChunk 68 21 21 9 89 2 11 cML_v141 rIL_v141 130 40 30 168497 1579542 = (261423, 4719366) := by decide +kernel
private theorem hPK_v141_2 : pluckerChunk 68 21 21 9 89 2 11 cML_v141 rIL_v141 130 30 0 261423 4719366 = (261602, 4730698) := by decide +kernel
private theorem hPK_v141 : pluckerUGFast 68 21 21 9 89 2 = (261602, 4730698) := by
  apply pluckerUGFast_of_chunk hMF_v141 hsB_v141 hML_v141 hRL_v141
  rw [show 21 + 89 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_v141_0]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_v141_1]
  exact hPK_v141_2

theorem entry141_2031 : proved 2031 2340 sheet141 := by
  change skewCheck 2031 2340 139 0 ⟨50, 68, 21, 21, 9, 2, 98⟩ = true
  exact skewCheck_of_vals hTS_v141 hTR_v141 hPK_z141 hPK_v141 (by decide +kernel)

def sheet169 : Device := ⟨⟨42, 57, 17, 17, 7, 2, 97⟩, 179, 1⟩

private def cML_z169 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_z169 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem hMF_z169 : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem hsB_z169 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_z169 : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_z169 := by decide +kernel
private theorem hRL_z169 : buildRInf 1 88 200 1 = rIL_z169 := by decide +kernel
private theorem hPK_z169_0 : pluckerChunk 57 17 17 7 74 1 9 cML_z169 rIL_z169 88 40 51 0 0 = (100644, 942206) := by decide +kernel
private theorem hPK_z169_1 : pluckerChunk 57 17 17 7 74 1 9 cML_z169 rIL_z169 88 40 11 100644 942206 = (131336, 1938424) := by decide +kernel
private theorem hPK_z169_2 : pluckerChunk 57 17 17 7 74 1 9 cML_z169 rIL_z169 88 11 0 131336 1938424 = (131336, 1938424) := by decide +kernel
private theorem hPK_z169 : pluckerUGFast 57 17 17 7 74 1 = (131336, 1938424) := by
  apply pluckerUGFast_of_chunk hMF_z169 hsB_z169 hML_z169 hRL_z169
  rw [show 17 + 74 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z169_0]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z169_1]
  exact hPK_z169_2
private def cML_v169 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_v169 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem hMF_v169 : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem hsB_v169 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_v169 : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_v169 := by decide +kernel
private theorem hRL_v169 : buildRInf 2 88 200 1 = rIL_v169 := by decide +kernel
private theorem hTS_v169 : triStatsFast 57 17 17 7 = (4356, 141988, 46772) := by decide +kernel
private theorem hTR_v169_0 : triRankChunk 42 17 17 7 58 0 0 = 54795 := by decide +kernel
private theorem hTR_v169 : triRankFastB 42 57 17 17 7 = 54795 := by
  apply triRankFastB_of_chunk
  exact hTR_v169_0
private theorem hPK_v169_0 : pluckerChunk 57 17 17 7 74 2 9 cML_v169 rIL_v169 88 40 51 0 0 = (96540, 1042415) := by decide +kernel
private theorem hPK_v169_1 : pluckerChunk 57 17 17 7 74 2 9 cML_v169 rIL_v169 88 40 11 96540 1042415 = (122673, 1927450) := by decide +kernel
private theorem hPK_v169_2 : pluckerChunk 57 17 17 7 74 2 9 cML_v169 rIL_v169 88 11 0 122673 1927450 = (122673, 1927450) := by decide +kernel
private theorem hPK_v169 : pluckerUGFast 57 17 17 7 74 2 = (122673, 1927450) := by
  apply pluckerUGFast_of_chunk hMF_v169 hsB_v169 hML_v169 hRL_v169
  rw [show 17 + 74 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v169_0]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v169_1]
  exact hPK_v169_2

theorem entry169_2751 : proved 2751 2900 sheet169 := by
  change skewCheck 2751 2900 179 1 ⟨42, 57, 17, 17, 7, 2, 97⟩ = true
  exact skewCheck_of_vals hTS_v169 hTR_v169 hPK_z169 hPK_v169 (by decide +kernel)

def sheet197 : Device := ⟨⟨35, 48, 13, 13, 5, 1, 96⟩, 319, 0⟩

private def cML_z197 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_z197 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_z197 : cFastB 13 13 5 61 13 13 = 54 := by decide +kernel
private theorem hsB_z197 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_z197 : buildCMid 13 13 5 61 (nmin (48 + 1) 13) 0 = cML_z197 := by decide +kernel
private theorem hRL_z197 : buildRInf 0 54 200 1 = rIL_z197 := by decide +kernel
private theorem hPK_z197_0 : pluckerChunk 48 13 13 5 61 0 7 cML_z197 rIL_z197 54 40 34 0 0 = (54273, 494064) := by decide +kernel
private theorem hPK_z197_1 : pluckerChunk 48 13 13 5 61 0 7 cML_z197 rIL_z197 54 34 0 54273 494064 = (62239, 745707) := by decide +kernel
private theorem hPK_z197 : pluckerUGFast 48 13 13 5 61 0 = (62239, 745707) := by
  apply pluckerUGFast_of_chunk hMF_z197 hsB_z197 hML_z197 hRL_z197
  rw [show 13 + 61 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_z197_0]
  exact hPK_z197_1
private def cML_v197 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_v197 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem hMF_v197 : cFastB 13 13 5 61 13 13 = 54 := by decide +kernel
private theorem hsB_v197 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_v197 : buildCMid 13 13 5 61 (nmin (48 + 1) 13) 0 = cML_v197 := by decide +kernel
private theorem hRL_v197 : buildRInf 1 54 200 1 = rIL_v197 := by decide +kernel
private theorem hTS_v197 : triStatsFast 48 13 13 5 = (2295, 62280, 18650) := by decide +kernel
private theorem hTR_v197_0 : triRankChunk 35 13 13 5 49 0 0 = 24204 := by decide +kernel
private theorem hTR_v197 : triRankFastB 35 48 13 13 5 = 24204 := by
  apply triRankFastB_of_chunk
  exact hTR_v197_0
private theorem hPK_v197_0 : pluckerChunk 48 13 13 5 61 1 7 cML_v197 rIL_v197 54 40 34 0 0 = (51005, 544276) := by decide +kernel
private theorem hPK_v197_1 : pluckerChunk 48 13 13 5 61 1 7 cML_v197 rIL_v197 54 34 0 51005 544276 = (56955, 741930) := by decide +kernel
private theorem hPK_v197 : pluckerUGFast 48 13 13 5 61 1 = (56955, 741930) := by
  apply pluckerUGFast_of_chunk hMF_v197 hsB_v197 hML_v197 hRL_v197
  rw [show 13 + 61 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_v197_0]
  exact hPK_v197_1

theorem entry197_2751 : proved 2751 2900 sheet197 := by
  change skewCheck 2751 2900 319 0 ⟨35, 48, 13, 13, 5, 1, 96⟩ = true
  exact skewCheck_of_vals hTS_v197 hTR_v197 hPK_z197 hPK_v197 (by decide +kernel)

def sheet225 : Device := ⟨⟨29, 40, 10, 10, 3, 0, 134⟩, 229, 0⟩

private def cML_z225 : List ℕ := [1, 3, 6, 10, 14, 18, 22, 26, 29, 31]
private def rIL_z225 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem hMF_z225 : cFastB 10 10 3 50 10 10 = 32 := by decide +kernel
private theorem hsB_z225 : Nat.sqrt 32 = 5 := by decide +kernel
private theorem hML_z225 : buildCMid 10 10 3 50 (nmin (40 + 1) 10) 0 = cML_z225 := by decide +kernel
private theorem hRL_z225 : buildRInf 0 32 200 1 = rIL_z225 := by decide +kernel
private theorem hPK_z225_0 : pluckerChunk 40 10 10 3 50 0 5 cML_z225 rIL_z225 32 40 20 0 0 = (24909, 240830) := by decide +kernel
private theorem hPK_z225_1 : pluckerChunk 40 10 10 3 50 0 5 cML_z225 rIL_z225 32 20 0 24909 240830 = (25714, 266691) := by decide +kernel
private theorem hPK_z225 : pluckerUGFast 40 10 10 3 50 0 = (25714, 266691) := by
  apply pluckerUGFast_of_chunk hMF_z225 hsB_z225 hML_z225 hRL_z225
  rw [show 10 + 50 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_z225_0]
  exact hPK_z225_1
private def cML_v225 : List ℕ := [1, 3, 6, 10, 14, 18, 22, 26, 29, 31]
private def rIL_v225 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem hMF_v225 : cFastB 10 10 3 50 10 10 = 32 := by decide +kernel
private theorem hsB_v225 : Nat.sqrt 32 = 5 := by decide +kernel
private theorem hML_v225 : buildCMid 10 10 3 50 (nmin (40 + 1) 10) 0 = cML_v225 := by decide +kernel
private theorem hRL_v225 : buildRInf 0 32 200 1 = rIL_v225 := by decide +kernel
private theorem hTS_v225 : triStatsFast 40 10 10 3 = (1152, 25816, 6920) := by decide +kernel
private theorem hTR_v225_0 : triRankChunk 29 10 10 3 41 0 0 = 10180 := by decide +kernel
private theorem hTR_v225 : triRankFastB 29 40 10 10 3 = 10180 := by
  apply triRankFastB_of_chunk
  exact hTR_v225_0
private theorem hPK_v225_0 : pluckerChunk 40 10 10 3 50 0 5 cML_v225 rIL_v225 32 40 20 0 0 = (24909, 240830) := by decide +kernel
private theorem hPK_v225_1 : pluckerChunk 40 10 10 3 50 0 5 cML_v225 rIL_v225 32 20 0 24909 240830 = (25714, 266691) := by decide +kernel
private theorem hPK_v225 : pluckerUGFast 40 10 10 3 50 0 = (25714, 266691) := by
  apply pluckerUGFast_of_chunk hMF_v225 hsB_v225 hML_v225 hRL_v225
  rw [show 10 + 50 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_v225_0]
  exact hPK_v225_1

theorem entry225_3201 : proved 3201 3429 sheet225 := by
  change skewCheck 3201 3429 229 0 ⟨29, 40, 10, 10, 3, 0, 134⟩ = true
  exact skewCheck_of_vals hTS_v225 hTR_v225 hPK_z225 hPK_v225 (by decide +kernel)


end Koala7039.Projection.Cases
