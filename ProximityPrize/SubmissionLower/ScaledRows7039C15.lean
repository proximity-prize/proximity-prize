import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet15 : Device := ⟨⟨108, 148, 42, 42, 17, 25, 366⟩, 25000000, 17⟩

private def cML_z15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 332, 348, 363, 377, 390, 402, 413, 423, 432, 440, 447, 453, 458, 462, 465, 467]
private def rIL_z15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441]
private theorem hMF_z15 : cFastB 42 42 17 190 42 42 = 468 := by decide +kernel
private theorem hsB_z15 : Nat.sqrt 468 = 21 := by decide +kernel
private theorem hML_z15 : buildCMid 42 42 17 190 (nmin (148 + 1) 42) 0 = cML_z15 := by decide +kernel
private theorem hRL_z15 : buildRInf 17 468 200 1 = rIL_z15 := by decide +kernel
private theorem hPK_z15_0 : pluckerChunk 148 42 42 17 190 17 21 cML_z15 rIL_z15 468 40 192 0 0 = (673565, 14179433) := by decide +kernel
private theorem hPK_z15_1 : pluckerChunk 148 42 42 17 190 17 21 cML_z15 rIL_z15 468 40 152 673565 14179433 = (2311174, 78165641) := by decide +kernel
private theorem hPK_z15_2 : pluckerChunk 148 42 42 17 190 17 21 cML_z15 rIL_z15 468 40 112 2311174 78165641 = (3206334, 147875681) := by decide +kernel
private theorem hPK_z15_3 : pluckerChunk 148 42 42 17 190 17 21 cML_z15 rIL_z15 468 40 72 3206334 147875681 = (3396042, 169082455) := by decide +kernel
private theorem hPK_z15_4 : pluckerChunk 148 42 42 17 190 17 21 cML_z15 rIL_z15 468 40 32 3396042 169082455 = (3396042, 169082455) := by decide +kernel
private theorem hPK_z15_5 : pluckerChunk 148 42 42 17 190 17 21 cML_z15 rIL_z15 468 32 0 3396042 169082455 = (3396042, 169082455) := by decide +kernel
private theorem hPK_z15 : pluckerUGFast 148 42 42 17 190 17 = (3396042, 169082455) := by
  apply pluckerUGFast_of_chunk hMF_z15 hsB_z15 hML_z15 hRL_z15
  rw [show 42 + 190 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_z15_0]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_z15_1]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_z15_2]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_z15_3]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_z15_4]
  exact hPK_z15_5
private def cML_v15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 332, 348, 363, 377, 390, 402, 413, 423, 432, 440, 447, 453, 458, 462, 465, 467]
private def rIL_v15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432]
private theorem hMF_v15 : cFastB 42 42 17 190 42 42 = 468 := by decide +kernel
private theorem hsB_v15 : Nat.sqrt 468 = 21 := by decide +kernel
private theorem hML_v15 : buildCMid 42 42 17 190 (nmin (148 + 1) 42) 0 = cML_v15 := by decide +kernel
private theorem hRL_v15 : buildRInf 25 468 200 1 = rIL_v15 := by decide +kernel
private theorem hTS_v15 : triStatsFast 148 42 42 17 = (59904, 5042427, 1604214) := by decide +kernel
private theorem hTR_v15_0 : triRankChunk 108 42 42 17 80 69 0 = 459352 := by decide +kernel
private theorem hTR_v15_1 : triRankChunk 108 42 42 17 69 0 459352 = 1905281 := by decide +kernel
private theorem hTR_v15 : triRankFastB 108 148 42 42 17 = 1905281 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_v15_0]
  exact hTR_v15_1
private theorem hPK_v15_0 : pluckerChunk 148 42 42 17 190 25 21 cML_v15 rIL_v15 468 40 192 0 0 = (626069, 18190897) := by decide +kernel
private theorem hPK_v15_1 : pluckerChunk 148 42 42 17 190 25 21 cML_v15 rIL_v15 468 40 152 626069 18190897 = (2111390, 88166205) := by decide +kernel
private theorem hPK_v15_2 : pluckerChunk 148 42 42 17 190 25 21 cML_v15 rIL_v15 468 40 112 2111390 88166205 = (2853470, 151693605) := by decide +kernel
private theorem hPK_v15_3 : pluckerChunk 148 42 42 17 190 25 21 cML_v15 rIL_v15 468 40 72 2853470 151693605 = (2951804, 163301611) := by decide +kernel
private theorem hPK_v15_4 : pluckerChunk 148 42 42 17 190 25 21 cML_v15 rIL_v15 468 40 32 2951804 163301611 = (2951804, 163301611) := by decide +kernel
private theorem hPK_v15_5 : pluckerChunk 148 42 42 17 190 25 21 cML_v15 rIL_v15 468 32 0 2951804 163301611 = (2951804, 163301611) := by decide +kernel
private theorem hPK_v15 : pluckerUGFast 148 42 42 17 190 25 = (2951804, 163301611) := by
  apply pluckerUGFast_of_chunk hMF_v15 hsB_v15 hML_v15 hRL_v15
  rw [show 42 + 190 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_v15_0]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_v15_1]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_v15_2]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_v15_3]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_v15_4]
  exact hPK_v15_5

theorem entry15_2601 : proved 2601 2750 sheet15 := by
  change skewCheck 2601 2750 25000000 17 ⟨108, 148, 42, 42, 17, 25, 366⟩ = true
  exact skewCheck_of_vals hTS_v15 hTR_v15 hPK_z15 hPK_v15 (by decide +kernel)

def sheet43 : Device := ⟨⟨79, 108, 32, 32, 13, 22, 305⟩, 269, 2⟩

private def cML_z43 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_z43 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263]
private theorem hMF_z43 : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem hsB_z43 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_z43 : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_z43 := by decide +kernel
private theorem hRL_z43 : buildRInf 2 280 200 1 = rIL_z43 := by decide +kernel
private theorem hPK_z43_0 : pluckerChunk 108 32 32 13 140 2 16 cML_z43 rIL_z43 280 40 132 0 0 = (476348, 3163567) := by decide +kernel
private theorem hPK_z43_1 : pluckerChunk 108 32 32 13 140 2 16 cML_z43 rIL_z43 280 40 92 476348 3163567 = (1193078, 22546055) := by decide +kernel
private theorem hPK_z43_2 : pluckerChunk 108 32 32 13 140 2 16 cML_z43 rIL_z43 280 40 52 1193078 22546055 = (1466604, 39853915) := by decide +kernel
private theorem hPK_z43_3 : pluckerChunk 108 32 32 13 140 2 16 cML_z43 rIL_z43 280 40 12 1466604 39853915 = (1475088, 40642038) := by decide +kernel
private theorem hPK_z43_4 : pluckerChunk 108 32 32 13 140 2 16 cML_z43 rIL_z43 280 12 0 1475088 40642038 = (1475088, 40642038) := by decide +kernel
private theorem hPK_z43 : pluckerUGFast 108 32 32 13 140 2 = (1475088, 40642038) := by
  apply pluckerUGFast_of_chunk hMF_z43 hsB_z43 hML_z43 hRL_z43
  rw [show 32 + 140 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_z43_0]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_z43_1]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_z43_2]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_z43_3]
  exact hPK_z43_4
private def cML_v43 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_v43 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem hMF_v43 : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem hsB_v43 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_v43 : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_v43 := by decide +kernel
private theorem hRL_v43 : buildRInf 22 280 200 1 = rIL_v43 := by decide +kernel
private theorem hTS_v43 : triStatsFast 108 32 32 13 = (26040, 1607550, 529725) := by decide +kernel
private theorem hTR_v43_0 : triRankChunk 79 32 32 13 80 29 0 = 390136 := by decide +kernel
private theorem hTR_v43_1 : triRankChunk 79 32 32 13 29 0 390136 = 605041 := by decide +kernel
private theorem hTR_v43 : triRankFastB 79 108 32 32 13 = 605041 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_v43_0]
  exact hTR_v43_1
private theorem hPK_v43_0 : pluckerChunk 108 32 32 13 140 22 16 cML_v43 rIL_v43 280 40 132 0 0 = (365495, 9966374) := by decide +kernel
private theorem hPK_v43_1 : pluckerChunk 108 32 32 13 140 22 16 cML_v43 rIL_v43 280 40 92 365495 9966374 = (800895, 32198774) := by decide +kernel
private theorem hPK_v43_2 : pluckerChunk 108 32 32 13 140 22 16 cML_v43 rIL_v43 280 40 52 800895 32198774 = (853665, 36548981) := by decide +kernel
private theorem hPK_v43_3 : pluckerChunk 108 32 32 13 140 22 16 cML_v43 rIL_v43 280 40 12 853665 36548981 = (853665, 36548981) := by decide +kernel
private theorem hPK_v43_4 : pluckerChunk 108 32 32 13 140 22 16 cML_v43 rIL_v43 280 12 0 853665 36548981 = (853665, 36548981) := by decide +kernel
private theorem hPK_v43 : pluckerUGFast 108 32 32 13 140 22 = (853665, 36548981) := by
  apply pluckerUGFast_of_chunk hMF_v43 hsB_v43 hML_v43 hRL_v43
  rw [show 32 + 140 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_v43_0]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_v43_1]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_v43_2]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_v43_3]
  exact hPK_v43_4

theorem entry43_2341 : proved 2341 2600 sheet43 := by
  change skewCheck 2341 2600 269 2 ⟨79, 108, 32, 32, 13, 22, 305⟩ = true
  exact skewCheck_of_vals hTS_v43 hTR_v43 hPK_z43 hPK_v43 (by decide +kernel)

def sheet71 : Device := ⟨⟨72, 98, 29, 29, 10, 5, 95⟩, 8500000, 10⟩

private def cML_z71 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_z71 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215]
private theorem hMF_z71 : cFastB 29 29 10 127 29 29 = 220 := by decide +kernel
private theorem hsB_z71 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem hML_z71 : buildCMid 29 29 10 127 (nmin (98 + 1) 29) 0 = cML_z71 := by decide +kernel
private theorem hRL_z71 : buildRInf 10 220 200 1 = rIL_z71 := by decide +kernel
private theorem hPK_z71_0 : pluckerChunk 98 29 29 10 127 10 14 cML_z71 rIL_z71 220 40 116 0 0 = (331842, 5366623) := by decide +kernel
private theorem hPK_z71_1 : pluckerChunk 98 29 29 10 127 10 14 cML_z71 rIL_z71 220 40 76 331842 5366623 = (681042, 19951023) := by decide +kernel
private theorem hPK_z71_2 : pluckerChunk 98 29 29 10 127 10 14 cML_z71 rIL_z71 220 40 36 681042 19951023 = (725697, 23215012) := by decide +kernel
private theorem hPK_z71_3 : pluckerChunk 98 29 29 10 127 10 14 cML_z71 rIL_z71 220 36 0 725697 23215012 = (725697, 23215012) := by decide +kernel
private theorem hPK_z71 : pluckerUGFast 98 29 29 10 127 10 = (725697, 23215012) := by
  apply pluckerUGFast_of_chunk hMF_z71 hsB_z71 hML_z71 hRL_z71
  rw [show 29 + 127 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_z71_0]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_z71_1]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_z71_2]
  exact hPK_z71_3
private def cML_v71 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_v71 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211]
private theorem hMF_v71 : cFastB 29 29 10 127 29 29 = 220 := by decide +kernel
private theorem hsB_v71 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem hML_v71 : buildCMid 29 29 10 127 (nmin (98 + 1) 29) 0 = cML_v71 := by decide +kernel
private theorem hRL_v71 : buildRInf 5 220 200 1 = rIL_v71 := by decide +kernel
private theorem hTS_v71 : triStatsFast 98 29 29 10 = (18590, 1040930, 334400) := by decide +kernel
private theorem hTR_v71_0 : triRankChunk 72 29 29 10 80 19 0 = 325871 := by decide +kernel
private theorem hTR_v71_1 : triRankChunk 72 29 29 10 19 0 325871 = 396986 := by decide +kernel
private theorem hTR_v71 : triRankFastB 72 98 29 29 10 = 396986 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_v71_0]
  exact hTR_v71_1
private theorem hPK_v71_0 : pluckerChunk 98 29 29 10 127 5 14 cML_v71 rIL_v71 220 40 116 0 0 = (357569, 3859664) := by decide +kernel
private theorem hPK_v71_1 : pluckerChunk 98 29 29 10 127 5 14 cML_v71 rIL_v71 220 40 76 357569 3859664 = (764895, 18312511) := by decide +kernel
private theorem hPK_v71_2 : pluckerChunk 98 29 29 10 127 5 14 cML_v71 rIL_v71 220 40 36 764895 18312511 = (844166, 23716358) := by decide +kernel
private theorem hPK_v71_3 : pluckerChunk 98 29 29 10 127 5 14 cML_v71 rIL_v71 220 36 0 844166 23716358 = (844166, 23716358) := by decide +kernel
private theorem hPK_v71 : pluckerUGFast 98 29 29 10 127 5 = (844166, 23716358) := by
  apply pluckerUGFast_of_chunk hMF_v71 hsB_v71 hML_v71 hRL_v71
  rw [show 29 + 127 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_v71_0]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_v71_1]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_v71_2]
  exact hPK_v71_3

theorem entry71_3201 : proved 3201 3429 sheet71 := by
  change skewCheck 3201 3429 8500000 10 ⟨72, 98, 29, 29, 10, 5, 95⟩ = true
  exact skewCheck_of_vals hTS_v71 hTR_v71 hPK_z71 hPK_v71 (by decide +kernel)

def sheet99 : Device := ⟨⟨62, 85, 24, 24, 9, 16, 272⟩, 179, 1⟩

private def cML_z99 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_z99 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153]
private theorem hMF_z99 : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem hsB_z99 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem hML_z99 : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_z99 := by decide +kernel
private theorem hRL_z99 : buildRInf 1 160 200 1 = rIL_z99 := by decide +kernel
private theorem hPK_z99_0 : pluckerChunk 85 24 24 9 109 1 12 cML_z99 rIL_z99 160 40 93 0 0 = (265959, 1917151) := by decide +kernel
private theorem hPK_z99_1 : pluckerChunk 85 24 24 9 109 1 12 cML_z99 rIL_z99 160 40 53 265959 1917151 = (511168, 9805169) := by decide +kernel
private theorem hPK_z99_2 : pluckerChunk 85 24 24 9 109 1 12 cML_z99 rIL_z99 160 40 13 511168 9805169 = (540620, 11651825) := by decide +kernel
private theorem hPK_z99_3 : pluckerChunk 85 24 24 9 109 1 12 cML_z99 rIL_z99 160 13 0 540620 11651825 = (540620, 11651825) := by decide +kernel
private theorem hPK_z99 : pluckerUGFast 85 24 24 9 109 1 = (540620, 11651825) := by
  apply pluckerUGFast_of_chunk hMF_z99 hsB_z99 hML_z99 hRL_z99
  rw [show 24 + 109 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_z99_0]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_z99_1]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_z99_2]
  exact hPK_z99_3
private def cML_v99 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_v99 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem hMF_v99 : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem hsB_v99 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem hML_v99 : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_v99 := by decide +kernel
private theorem hRL_v99 : buildRInf 16 160 200 1 = rIL_v99 := by decide +kernel
private theorem hTS_v99 : triStatsFast 85 24 24 9 = (11840, 571880, 178430) := by decide +kernel
private theorem hTR_v99_0 : triRankChunk 62 24 24 9 80 6 0 = 214353 := by decide +kernel
private theorem hTR_v99_1 : triRankChunk 62 24 24 9 6 0 214353 = 217615 := by decide +kernel
private theorem hTR_v99 : triRankFastB 62 85 24 24 9 = 217615 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_v99_0]
  exact hTR_v99_1
private theorem hPK_v99_0 : pluckerChunk 85 24 24 9 109 16 12 cML_v99 rIL_v99 160 40 93 0 0 = (199845, 4732680) := by decide +kernel
private theorem hPK_v99_1 : pluckerChunk 85 24 24 9 109 16 12 cML_v99 rIL_v99 160 40 53 199845 4732680 = (320640, 10624439) := by decide +kernel
private theorem hPK_v99_2 : pluckerChunk 85 24 24 9 109 16 12 cML_v99 rIL_v99 160 40 13 320640 10624439 = (320797, 10637052) := by decide +kernel
private theorem hPK_v99_3 : pluckerChunk 85 24 24 9 109 16 12 cML_v99 rIL_v99 160 13 0 320797 10637052 = (320797, 10637052) := by decide +kernel
private theorem hPK_v99 : pluckerUGFast 85 24 24 9 109 16 = (320797, 10637052) := by
  apply pluckerUGFast_of_chunk hMF_v99 hsB_v99 hML_v99 hRL_v99
  rw [show 24 + 109 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_v99_0]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_v99_1]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_v99_2]
  exact hPK_v99_3

theorem entry99_3201 : proved 3201 3429 sheet99 := by
  change skewCheck 3201 3429 179 1 ⟨62, 85, 24, 24, 9, 16, 272⟩ = true
  exact skewCheck_of_vals hTS_v99 hTR_v99 hPK_z99 hPK_v99 (by decide +kernel)

def sheet127 : Device := ⟨⟨54, 74, 21, 21, 8, 14, 131⟩, 319, 0⟩

private def cML_z127 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_z127 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem hMF_z127 : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem hsB_z127 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem hML_z127 : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_z127 := by decide +kernel
private theorem hRL_z127 : buildRInf 0 126 200 1 = rIL_z127 := by decide +kernel
private theorem hPK_z127_0 : pluckerChunk 74 21 21 8 95 0 11 cML_z127 rIL_z127 126 40 76 0 0 = (194642, 1284912) := by decide +kernel
private theorem hPK_z127_1 : pluckerChunk 74 21 21 8 95 0 11 cML_z127 rIL_z127 126 40 36 194642 1284912 = (335767, 5753749) := by decide +kernel
private theorem hPK_z127_2 : pluckerChunk 74 21 21 8 95 0 11 cML_z127 rIL_z127 126 36 0 335767 5753749 = (341491, 6099219) := by decide +kernel
private theorem hPK_z127 : pluckerUGFast 74 21 21 8 95 0 = (341491, 6099219) := by
  apply pluckerUGFast_of_chunk hMF_z127 hsB_z127 hML_z127 hRL_z127
  rw [show 21 + 95 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_z127_0]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_z127_1]
  exact hPK_z127_2
private def cML_v127 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_v127 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem hMF_v127 : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem hsB_v127 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem hML_v127 : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_v127 := by decide +kernel
private theorem hRL_v127 : buildRInf 14 126 200 1 = rIL_v127 := by decide +kernel
private theorem hTS_v127 : triStatsFast 74 21 21 8 = (8127, 341922, 107214) := by decide +kernel
private theorem hTR_v127_0 : triRankChunk 54 21 21 8 75 0 0 = 130311 := by decide +kernel
private theorem hTR_v127 : triRankFastB 54 74 21 21 8 = 130311 := by
  apply triRankFastB_of_chunk
  exact hTR_v127_0
private theorem hPK_v127_0 : pluckerChunk 74 21 21 8 95 14 11 cML_v127 rIL_v127 126 40 76 0 0 = (139285, 3142218) := by decide +kernel
private theorem hPK_v127_1 : pluckerChunk 74 21 21 8 95 14 11 cML_v127 rIL_v127 126 40 36 139285 3142218 = (191461, 5546578) := by decide +kernel
private theorem hPK_v127_2 : pluckerChunk 74 21 21 8 95 14 11 cML_v127 rIL_v127 126 36 0 191461 5546578 = (191461, 5546578) := by decide +kernel
private theorem hPK_v127 : pluckerUGFast 74 21 21 8 95 14 = (191461, 5546578) := by
  apply pluckerUGFast_of_chunk hMF_v127 hsB_v127 hML_v127 hRL_v127
  rw [show 21 + 95 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_v127_0]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_v127_1]
  exact hPK_v127_2

theorem entry127_3201 : proved 3201 3429 sheet127 := by
  change skewCheck 3201 3429 319 0 ⟨54, 74, 21, 21, 8, 14, 131⟩ = true
  exact skewCheck_of_vals hTS_v127 hTR_v127 hPK_z127 hPK_v127 (by decide +kernel)

def sheet155 : Device := ⟨⟨46, 63, 18, 18, 6, 1, 94⟩, 8500000, 6⟩

private def cML_z155 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_z155 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81]
private theorem hMF_z155 : cFastB 18 18 6 81 18 18 = 91 := by decide +kernel
private theorem hsB_z155 : Nat.sqrt 91 = 9 := by decide +kernel
private theorem hML_z155 : buildCMid 18 18 6 81 (nmin (63 + 1) 18) 0 = cML_z155 := by decide +kernel
private theorem hRL_z155 : buildRInf 6 91 200 1 = rIL_z155 := by decide +kernel
private theorem hPK_z155_0 : pluckerChunk 63 18 18 6 81 6 9 cML_z155 rIL_z155 91 40 59 0 0 = (100895, 1561592) := by decide +kernel
private theorem hPK_z155_1 : pluckerChunk 63 18 18 6 81 6 9 cML_z155 rIL_z155 91 40 19 100895 1561592 = (128633, 2650229) := by decide +kernel
private theorem hPK_z155_2 : pluckerChunk 63 18 18 6 81 6 9 cML_z155 rIL_z155 91 19 0 128633 2650229 = (128633, 2650229) := by decide +kernel
private theorem hPK_z155 : pluckerUGFast 63 18 18 6 81 6 = (128633, 2650229) := by
  apply pluckerUGFast_of_chunk hMF_z155 hsB_z155 hML_z155 hRL_z155
  rw [show 18 + 81 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_z155_0]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_z155_1]
  exact hPK_z155_2
private def cML_v155 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_v155 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem hMF_v155 : cFastB 18 18 6 81 18 18 = 91 := by decide +kernel
private theorem hsB_v155 : Nat.sqrt 91 = 9 := by decide +kernel
private theorem hML_v155 : buildCMid 18 18 6 81 (nmin (63 + 1) 18) 0 = cML_v155 := by decide +kernel
private theorem hRL_v155 : buildRInf 1 91 200 1 = rIL_v155 := by decide +kernel
private theorem hTS_v155 : triStatsFast 63 18 18 6 = (5005, 179361, 55342) := by decide +kernel
private theorem hTR_v155_0 : triRankChunk 46 18 18 6 64 0 0 = 68600 := by decide +kernel
private theorem hTR_v155 : triRankFastB 46 63 18 18 6 = 68600 := by
  apply triRankFastB_of_chunk
  exact hTR_v155_0
private theorem hPK_v155_0 : pluckerChunk 63 18 18 6 81 1 9 cML_v155 rIL_v155 91 40 59 0 0 = (118257, 1099152) := by decide +kernel
private theorem hPK_v155_1 : pluckerChunk 63 18 18 6 81 1 9 cML_v155 rIL_v155 91 40 19 118257 1099152 = (166532, 2732166) := by decide +kernel
private theorem hPK_v155_2 : pluckerChunk 63 18 18 6 81 1 9 cML_v155 rIL_v155 91 19 0 166532 2732166 = (166532, 2732166) := by decide +kernel
private theorem hPK_v155 : pluckerUGFast 63 18 18 6 81 1 = (166532, 2732166) := by
  apply pluckerUGFast_of_chunk hMF_v155 hsB_v155 hML_v155 hRL_v155
  rw [show 18 + 81 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_v155_0]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_v155_1]
  exact hPK_v155_2

theorem entry155_3201 : proved 3201 3429 sheet155 := by
  change skewCheck 3201 3429 8500000 6 ⟨46, 63, 18, 18, 6, 1, 94⟩ = true
  exact skewCheck_of_vals hTS_v155 hTR_v155 hPK_z155 hPK_v155 (by decide +kernel)

def sheet183 : Device := ⟨⟨38, 52, 15, 15, 6, 1, 67⟩, 319, 0⟩

private def cML_z183 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_z183 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem hMF_z183 : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem hsB_z183 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_z183 : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_z183 := by decide +kernel
private theorem hRL_z183 : buildRInf 0 70 200 1 = rIL_z183 := by decide +kernel
private theorem hPK_z183_0 : pluckerChunk 52 15 15 6 67 0 8 cML_z183 rIL_z183 70 40 42 0 0 = (76521, 645833) := by decide +kernel
private theorem hPK_z183_1 : pluckerChunk 52 15 15 6 67 0 8 cML_z183 rIL_z183 70 40 2 76521 645833 = (94281, 1196578) := by decide +kernel
private theorem hPK_z183_2 : pluckerChunk 52 15 15 6 67 0 8 cML_z183 rIL_z183 70 2 0 94281 1196578 = (94281, 1196578) := by decide +kernel
private theorem hPK_z183 : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := by
  apply pluckerUGFast_of_chunk hMF_z183 hsB_z183 hML_z183 hRL_z183
  rw [show 15 + 67 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_z183_0]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_z183_1]
  exact hPK_z183_2
private def cML_v183 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_v183 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_v183 : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem hsB_v183 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_v183 : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_v183 := by decide +kernel
private theorem hRL_v183 : buildRInf 1 70 200 1 = rIL_v183 := by decide +kernel
private theorem hTS_v183 : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := by decide +kernel
private theorem hTR_v183_0 : triRankChunk 38 15 15 6 53 0 0 = 36134 := by decide +kernel
private theorem hTR_v183 : triRankFastB 38 52 15 15 6 = 36134 := by
  apply triRankFastB_of_chunk
  exact hTR_v183_0
private theorem hPK_v183_0 : pluckerChunk 52 15 15 6 67 1 8 cML_v183 rIL_v183 70 40 42 0 0 = (72541, 728160) := by decide +kernel
private theorem hPK_v183_1 : pluckerChunk 52 15 15 6 67 1 8 cML_v183 rIL_v183 70 40 2 72541 728160 = (86716, 1191345) := by decide +kernel
private theorem hPK_v183_2 : pluckerChunk 52 15 15 6 67 1 8 cML_v183 rIL_v183 70 2 0 86716 1191345 = (86716, 1191345) := by decide +kernel
private theorem hPK_v183 : pluckerUGFast 52 15 15 6 67 1 = (86716, 1191345) := by
  apply pluckerUGFast_of_chunk hMF_v183 hsB_v183 hML_v183 hRL_v183
  rw [show 15 + 67 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_v183_0]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_v183_1]
  exact hPK_v183_2

theorem entry183_2601 : proved 2601 2750 sheet183 := by
  change skewCheck 2601 2750 319 0 ⟨38, 52, 15, 15, 6, 1, 67⟩ = true
  exact skewCheck_of_vals hTS_v183 hTR_v183 hPK_z183 hPK_v183 (by decide +kernel)

def sheet211 : Device := ⟨⟨33, 45, 13, 13, 5, 0, 113⟩, 139, 0⟩

private def cML_z211 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_z211 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_z211 : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem hsB_z211 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_z211 : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_z211 := by decide +kernel
private theorem hRL_z211 : buildRInf 0 54 200 1 = rIL_z211 := by decide +kernel
private theorem hPK_z211_0 : pluckerChunk 45 13 13 5 58 0 7 cML_z211 rIL_z211 54 40 31 0 0 = (49146, 437433) := by decide +kernel
private theorem hPK_z211_1 : pluckerChunk 45 13 13 5 58 0 7 cML_z211 rIL_z211 54 31 0 49146 437433 = (54628, 605457) := by decide +kernel
private theorem hPK_z211 : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk hMF_z211 hsB_z211 hML_z211 hRL_z211
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_z211_0]
  exact hPK_z211_1
private def cML_v211 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_v211 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_v211 : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem hsB_v211 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_v211 : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_v211 := by decide +kernel
private theorem hRL_v211 : buildRInf 0 54 200 1 = rIL_v211 := by decide +kernel
private theorem hTS_v211 : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := by decide +kernel
private theorem hTR_v211_0 : triRankChunk 33 13 13 5 46 0 0 = 21180 := by decide +kernel
private theorem hTR_v211 : triRankFastB 33 45 13 13 5 = 21180 := by
  apply triRankFastB_of_chunk
  exact hTR_v211_0
private theorem hPK_v211_0 : pluckerChunk 45 13 13 5 58 0 7 cML_v211 rIL_v211 54 40 31 0 0 = (49146, 437433) := by decide +kernel
private theorem hPK_v211_1 : pluckerChunk 45 13 13 5 58 0 7 cML_v211 rIL_v211 54 31 0 49146 437433 = (54628, 605457) := by decide +kernel
private theorem hPK_v211 : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk hMF_v211 hsB_v211 hML_v211 hRL_v211
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_v211_0]
  exact hPK_v211_1

theorem entry211_2601 : proved 2601 2750 sheet211 := by
  change skewCheck 2601 2750 139 0 ⟨33, 45, 13, 13, 5, 0, 113⟩ = true
  exact skewCheck_of_vals hTS_v211 hTR_v211 hPK_z211 hPK_v211 (by decide +kernel)


end Koala7039.Projection.Cases
