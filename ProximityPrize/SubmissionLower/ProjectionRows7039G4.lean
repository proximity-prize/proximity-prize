import ProximityPrize.SubmissionLower.ProjectionRule7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 24000
namespace Koala7039.Projection
open Koala7000.MiddleBanks
def device4 : Device := ⟨⟨113, 153, 49, 49, 22, 35, 179⟩, 207, 0⟩

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 413, 434, 454, 473, 491, 508, 524, 539, 553, 566, 578, 589, 599, 608, 616, 623, 629, 634, 638, 641, 643]
private def rIL_z4 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600, 625]
private theorem hMF_z4 : cFastB 49 49 22 202 49 49 = 644 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 644 = 25 := by decide +kernel
private theorem hML_z4 : buildCMid 49 49 22 202 (nmin (153 + 1) 49) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 0 644 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 153 49 49 22 202 0 25 cML_z4 rIL_z4 644 40 211 0 0 = (806001, 3241551) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 153 49 49 22 202 0 25 cML_z4 rIL_z4 644 40 171 806001 3241551 = (3714711, 38623275) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 153 49 49 22 202 0 25 cML_z4 rIL_z4 644 40 131 3714711 38623275 = (5923426, 131519928) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 153 49 49 22 202 0 25 cML_z4 rIL_z4 644 40 91 5923426 131519928 = (7104506, 226453968) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 153 49 49 22 202 0 25 cML_z4 rIL_z4 644 40 51 7104506 226453968 = (7365426, 256248787) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 153 49 49 22 202 0 25 cML_z4 rIL_z4 644 40 11 7365426 256248787 = (7365508, 256261020) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 153 49 49 22 202 0 25 cML_z4 rIL_z4 644 11 0 7365508 256261020 = (7365508, 256261020) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 153 49 49 22 202 0 = (7365508, 256261020) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 49 + 202 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  exact hPK_z4_6
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 413, 434, 454, 473, 491, 508, 524, 539, 553, 566, 578, 589, 599, 608, 616, 623, 629, 634, 638, 641, 643]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631]
private theorem hMF_v4 : cFastB 49 49 22 202 49 49 = 644 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 644 = 25 := by decide +kernel
private theorem hML_v4 : buildCMid 49 49 22 202 (nmin (153 + 1) 49) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 35 644 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 153 49 49 22 = (83398, 7366394, 2628164) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 113 49 49 22 80 74 0 = 676040 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 113 49 49 22 74 0 676040 = 2759611 := by decide +kernel
private theorem hTR_v4 : triRankFastB 113 153 49 49 22 = 2759611 := by
  apply triRankFastB_of_chunk
  rw [show 153 + 1 = 80 + 74 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  exact hTR_v4_1
private theorem hPK_v4_0 : pluckerChunk 153 49 49 22 202 35 25 cML_v4 rIL_v4 644 40 211 0 0 = (597751, 23335471) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 153 49 49 22 202 35 25 cML_v4 rIL_v4 644 40 171 597751 23335471 = (2490756, 122458095) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 153 49 49 22 202 35 25 cML_v4 rIL_v4 644 40 131 2490756 122458095 = (3457557, 208728355) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 153 49 49 22 202 35 25 cML_v4 rIL_v4 644 40 91 3457557 208728355 = (3571853, 222681625) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 153 49 49 22 202 35 25 cML_v4 rIL_v4 644 40 51 3571853 222681625 = (3571853, 222681625) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 153 49 49 22 202 35 25 cML_v4 rIL_v4 644 40 11 3571853 222681625 = (3571853, 222681625) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 153 49 49 22 202 35 25 cML_v4 rIL_v4 644 11 0 3571853 222681625 = (3571853, 222681625) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 153 49 49 22 202 35 = (3571853, 222681625) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 49 + 202 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  exact hPK_v4_6

theorem checked4_1761 : proved 1761 2030 device4 := by
  change skewCheck 1761 2030 207 0 ⟨113, 153, 49, 49, 22, 35, 179⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

def device13 : Device := ⟨⟨81, 111, 32, 32, 14, 32, 315⟩, 459, 1⟩

private def cML_z13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_z13 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem hMF_z13 : cFastB 32 32 14 143 32 32 = 285 := by decide +kernel
private theorem hsB_z13 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem hML_z13 : buildCMid 32 32 14 143 (nmin (111 + 1) 32) 0 = cML_z13 := by decide +kernel
private theorem hRL_z13 : buildRInf 1 285 200 1 = rIL_z13 := by decide +kernel
private theorem hPK_z13_0 : pluckerChunk 111 32 32 14 143 1 16 cML_z13 rIL_z13 285 40 135 0 0 = (503161, 2762803) := by decide +kernel
private theorem hPK_z13_1 : pluckerChunk 111 32 32 14 143 1 16 cML_z13 rIL_z13 285 40 95 503161 2762803 = (1294413, 22395186) := by decide +kernel
private theorem hPK_z13_2 : pluckerChunk 111 32 32 14 143 1 16 cML_z13 rIL_z13 285 40 55 1294413 22395186 = (1635128, 43355250) := by decide +kernel
private theorem hPK_z13_3 : pluckerChunk 111 32 32 14 143 1 16 cML_z13 rIL_z13 285 40 15 1635128 43355250 = (1657083, 45359511) := by decide +kernel
private theorem hPK_z13_4 : pluckerChunk 111 32 32 14 143 1 16 cML_z13 rIL_z13 285 15 0 1657083 45359511 = (1657083, 45359511) := by decide +kernel
private theorem hPK_z13 : pluckerUGFast 111 32 32 14 143 1 = (1657083, 45359511) := by
  apply pluckerUGFast_of_chunk hMF_z13 hsB_z13 hML_z13 hRL_z13
  rw [show 32 + 143 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_z13_0]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_z13_1]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_z13_2]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_z13_3]
  exact hPK_z13_4
private def cML_v13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_v13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem hMF_v13 : cFastB 32 32 14 143 32 32 = 285 := by decide +kernel
private theorem hsB_v13 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem hML_v13 : buildCMid 32 32 14 143 (nmin (111 + 1) 32) 0 = cML_v13 := by decide +kernel
private theorem hRL_v13 : buildRInf 32 285 200 1 = rIL_v13 := by decide +kernel
private theorem hTS_v13 : triStatsFast 111 32 32 14 = (27360, 1730425, 561650) := by decide +kernel
private theorem hTR_v13_0 : triRankChunk 81 32 32 14 80 32 0 = 383304 := by decide +kernel
private theorem hTR_v13_1 : triRankChunk 81 32 32 14 32 0 383304 = 652439 := by decide +kernel
private theorem hTR_v13 : triRankFastB 81 111 32 32 14 = 652439 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_v13_0]
  exact hTR_v13_1
private theorem hPK_v13_0 : pluckerChunk 111 32 32 14 143 32 16 cML_v13 rIL_v13 285 40 135 0 0 = (331209, 12325639) := by decide +kernel
private theorem hPK_v13_1 : pluckerChunk 111 32 32 14 143 32 16 cML_v13 rIL_v13 285 40 95 331209 12325639 = (695909, 34305118) := by decide +kernel
private theorem hPK_v13_2 : pluckerChunk 111 32 32 14 143 32 16 cML_v13 rIL_v13 285 40 55 695909 34305118 = (719399, 36438115) := by decide +kernel
private theorem hPK_v13_3 : pluckerChunk 111 32 32 14 143 32 16 cML_v13 rIL_v13 285 40 15 719399 36438115 = (719399, 36438115) := by decide +kernel
private theorem hPK_v13_4 : pluckerChunk 111 32 32 14 143 32 16 cML_v13 rIL_v13 285 15 0 719399 36438115 = (719399, 36438115) := by decide +kernel
private theorem hPK_v13 : pluckerUGFast 111 32 32 14 143 32 = (719399, 36438115) := by
  apply pluckerUGFast_of_chunk hMF_v13 hsB_v13 hML_v13 hRL_v13
  rw [show 32 + 143 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_v13_0]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_v13_1]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_v13_2]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_v13_3]
  exact hPK_v13_4

theorem checked13_2601 : proved 2601 2900 device13 := by
  change skewCheck 2601 2900 459 1 ⟨81, 111, 32, 32, 14, 32, 315⟩ = true
  exact skewCheck_of_vals hTS_v13 hTR_v13 hPK_z13 hPK_v13 (by decide +kernel)

def device22 : Device := ⟨⟨72, 98, 29, 29, 10, 5, 95⟩, 8500000, 10⟩

private def cML_z22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_z22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215]
private theorem hMF_z22 : cFastB 29 29 10 127 29 29 = 220 := by decide +kernel
private theorem hsB_z22 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem hML_z22 : buildCMid 29 29 10 127 (nmin (98 + 1) 29) 0 = cML_z22 := by decide +kernel
private theorem hRL_z22 : buildRInf 10 220 200 1 = rIL_z22 := by decide +kernel
private theorem hPK_z22_0 : pluckerChunk 98 29 29 10 127 10 14 cML_z22 rIL_z22 220 40 116 0 0 = (331842, 5366623) := by decide +kernel
private theorem hPK_z22_1 : pluckerChunk 98 29 29 10 127 10 14 cML_z22 rIL_z22 220 40 76 331842 5366623 = (681042, 19951023) := by decide +kernel
private theorem hPK_z22_2 : pluckerChunk 98 29 29 10 127 10 14 cML_z22 rIL_z22 220 40 36 681042 19951023 = (725697, 23215012) := by decide +kernel
private theorem hPK_z22_3 : pluckerChunk 98 29 29 10 127 10 14 cML_z22 rIL_z22 220 36 0 725697 23215012 = (725697, 23215012) := by decide +kernel
private theorem hPK_z22 : pluckerUGFast 98 29 29 10 127 10 = (725697, 23215012) := by
  apply pluckerUGFast_of_chunk hMF_z22 hsB_z22 hML_z22 hRL_z22
  rw [show 29 + 127 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_z22_0]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_z22_1]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_z22_2]
  exact hPK_z22_3
private def cML_v22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_v22 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211]
private theorem hMF_v22 : cFastB 29 29 10 127 29 29 = 220 := by decide +kernel
private theorem hsB_v22 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem hML_v22 : buildCMid 29 29 10 127 (nmin (98 + 1) 29) 0 = cML_v22 := by decide +kernel
private theorem hRL_v22 : buildRInf 5 220 200 1 = rIL_v22 := by decide +kernel
private theorem hTS_v22 : triStatsFast 98 29 29 10 = (18590, 1040930, 334400) := by decide +kernel
private theorem hTR_v22_0 : triRankChunk 72 29 29 10 80 19 0 = 325871 := by decide +kernel
private theorem hTR_v22_1 : triRankChunk 72 29 29 10 19 0 325871 = 396986 := by decide +kernel
private theorem hTR_v22 : triRankFastB 72 98 29 29 10 = 396986 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_v22_0]
  exact hTR_v22_1
private theorem hPK_v22_0 : pluckerChunk 98 29 29 10 127 5 14 cML_v22 rIL_v22 220 40 116 0 0 = (357569, 3859664) := by decide +kernel
private theorem hPK_v22_1 : pluckerChunk 98 29 29 10 127 5 14 cML_v22 rIL_v22 220 40 76 357569 3859664 = (764895, 18312511) := by decide +kernel
private theorem hPK_v22_2 : pluckerChunk 98 29 29 10 127 5 14 cML_v22 rIL_v22 220 40 36 764895 18312511 = (844166, 23716358) := by decide +kernel
private theorem hPK_v22_3 : pluckerChunk 98 29 29 10 127 5 14 cML_v22 rIL_v22 220 36 0 844166 23716358 = (844166, 23716358) := by decide +kernel
private theorem hPK_v22 : pluckerUGFast 98 29 29 10 127 5 = (844166, 23716358) := by
  apply pluckerUGFast_of_chunk hMF_v22 hsB_v22 hML_v22 hRL_v22
  rw [show 29 + 127 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_v22_0]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_v22_1]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_v22_2]
  exact hPK_v22_3

theorem checked22_3201 : proved 3201 3429 device22 := by
  change skewCheck 3201 3429 8500000 10 ⟨72, 98, 29, 29, 10, 5, 95⟩ = true
  exact skewCheck_of_vals hTS_v22 hTR_v22 hPK_z22 hPK_v22 (by decide +kernel)

def device31 : Device := ⟨⟨52, 71, 21, 21, 8, 5, 113⟩, 199, 1⟩

private def cML_z31 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_z31 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118]
private theorem hMF_z31 : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem hsB_z31 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem hML_z31 : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_z31 := by decide +kernel
private theorem hRL_z31 : buildRInf 1 126 200 1 = rIL_z31 := by decide +kernel
private theorem hPK_z31_0 : pluckerChunk 71 21 21 8 92 1 11 cML_z31 rIL_z31 126 40 73 0 0 = (179215, 1450388) := by decide +kernel
private theorem hPK_z31_1 : pluckerChunk 71 21 21 8 92 1 11 cML_z31 rIL_z31 126 40 33 179215 1450388 = (292870, 5216031) := by decide +kernel
private theorem hPK_z31_2 : pluckerChunk 71 21 21 8 92 1 11 cML_z31 rIL_z31 126 33 0 292870 5216031 = (294420, 5311785) := by decide +kernel
private theorem hPK_z31 : pluckerUGFast 71 21 21 8 92 1 = (294420, 5311785) := by
  apply pluckerUGFast_of_chunk hMF_z31 hsB_z31 hML_z31 hRL_z31
  rw [show 21 + 92 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_z31_0]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_z31_1]
  exact hPK_z31_2
private def cML_v31 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_v31 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124]
private theorem hMF_v31 : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem hsB_v31 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem hML_v31 : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_v31 := by decide +kernel
private theorem hRL_v31 : buildRInf 5 126 200 1 = rIL_v31 := by decide +kernel
private theorem hTS_v31 : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem hTR_v31_0 : triRankChunk 52 21 21 8 72 0 0 = 119474 := by decide +kernel
private theorem hTR_v31 : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  exact hTR_v31_0
private theorem hPK_v31_0 : pluckerChunk 71 21 21 8 92 5 11 cML_v31 rIL_v31 126 40 73 0 0 = (160884, 2136075) := by decide +kernel
private theorem hPK_v31_1 : pluckerChunk 71 21 21 8 92 5 11 cML_v31 rIL_v31 126 40 33 160884 2136075 = (240755, 5202307) := by decide +kernel
private theorem hPK_v31_2 : pluckerChunk 71 21 21 8 92 5 11 cML_v31 rIL_v31 126 33 0 240755 5202307 = (240757, 5202448) := by decide +kernel
private theorem hPK_v31 : pluckerUGFast 71 21 21 8 92 5 = (240757, 5202448) := by
  apply pluckerUGFast_of_chunk hMF_v31 hsB_v31 hML_v31 hRL_v31
  rw [show 21 + 92 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_v31_0]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_v31_1]
  exact hPK_v31_2

theorem checked31_2601 : proved 2601 2900 device31 := by
  change skewCheck 2601 2900 199 1 ⟨52, 71, 21, 21, 8, 5, 113⟩ = true
  exact skewCheck_of_vals hTS_v31 hTR_v31 hPK_z31 hPK_v31 (by decide +kernel)

def device40 : Device := ⟨⟨45, 61, 18, 18, 8, 0, 129⟩, 229, 0⟩

private def cML_z40 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 71, 78, 84, 89, 93, 96, 98]
private def rIL_z40 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem hMF_z40 : cFastB 18 18 8 79 18 18 = 99 := by decide +kernel
private theorem hsB_z40 : Nat.sqrt 99 = 9 := by decide +kernel
private theorem hML_z40 : buildCMid 18 18 8 79 (nmin (61 + 1) 18) 0 = cML_z40 := by decide +kernel
private theorem hRL_z40 : buildRInf 0 99 200 1 = rIL_z40 := by decide +kernel
private theorem hPK_z40_0 : pluckerChunk 61 18 18 8 79 0 9 cML_z40 rIL_z40 99 40 57 0 0 = (126900, 940128) := by decide +kernel
private theorem hPK_z40_1 : pluckerChunk 61 18 18 8 79 0 9 cML_z40 rIL_z40 99 40 17 126900 940128 = (182820, 2678044) := by decide +kernel
private theorem hPK_z40_2 : pluckerChunk 61 18 18 8 79 0 9 cML_z40 rIL_z40 99 17 0 182820 2678044 = (182820, 2678044) := by decide +kernel
private theorem hPK_z40 : pluckerUGFast 61 18 18 8 79 0 = (182820, 2678044) := by
  apply pluckerUGFast_of_chunk hMF_z40 hsB_z40 hML_z40 hRL_z40
  rw [show 18 + 79 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_z40_0]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_z40_1]
  exact hPK_z40_2
private def cML_v40 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 71, 78, 84, 89, 93, 96, 98]
private def rIL_v40 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem hMF_v40 : cFastB 18 18 8 79 18 18 = 99 := by decide +kernel
private theorem hsB_v40 : Nat.sqrt 99 = 9 := by decide +kernel
private theorem hML_v40 : buildCMid 18 18 8 79 (nmin (61 + 1) 18) 0 = cML_v40 := by decide +kernel
private theorem hRL_v40 : buildRInf 0 99 200 1 = rIL_v40 := by decide +kernel
private theorem hTS_v40 : triStatsFast 61 18 18 8 = (5247, 182820, 60201) := by decide +kernel
private theorem hTR_v40_0 : triRankChunk 45 18 18 8 62 0 0 = 70838 := by decide +kernel
private theorem hTR_v40 : triRankFastB 45 61 18 18 8 = 70838 := by
  apply triRankFastB_of_chunk
  exact hTR_v40_0
private theorem hPK_v40_0 : pluckerChunk 61 18 18 8 79 0 9 cML_v40 rIL_v40 99 40 57 0 0 = (126900, 940128) := by decide +kernel
private theorem hPK_v40_1 : pluckerChunk 61 18 18 8 79 0 9 cML_v40 rIL_v40 99 40 17 126900 940128 = (182820, 2678044) := by decide +kernel
private theorem hPK_v40_2 : pluckerChunk 61 18 18 8 79 0 9 cML_v40 rIL_v40 99 17 0 182820 2678044 = (182820, 2678044) := by decide +kernel
private theorem hPK_v40 : pluckerUGFast 61 18 18 8 79 0 = (182820, 2678044) := by
  apply pluckerUGFast_of_chunk hMF_v40 hsB_v40 hML_v40 hRL_v40
  rw [show 18 + 79 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_v40_0]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_v40_1]
  exact hPK_v40_2

theorem checked40_1761 : proved 1761 2030 device40 := by
  change skewCheck 1761 2030 229 0 ⟨45, 61, 18, 18, 8, 0, 129⟩ = true
  exact skewCheck_of_vals hTS_v40 hTR_v40 hPK_z40 hPK_v40 (by decide +kernel)

def device49 : Device := ⟨⟨36, 49, 14, 14, 5, 0, 109⟩, 99, 0⟩

private def cML_z49 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_z49 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem hMF_z49 : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem hsB_z49 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem hML_z49 : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_z49 := by decide +kernel
private theorem hRL_z49 : buildRInf 0 60 200 1 = rIL_z49 := by decide +kernel
private theorem hPK_z49_0 : pluckerChunk 49 14 14 5 63 0 7 cML_z49 rIL_z49 60 40 37 0 0 = (61270, 538967) := by decide +kernel
private theorem hPK_z49_1 : pluckerChunk 49 14 14 5 63 0 7 cML_z49 rIL_z49 60 37 0 61270 538967 = (71782, 865907) := by decide +kernel
private theorem hPK_z49 : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk hMF_z49 hsB_z49 hML_z49 hRL_z49
  rw [show 14 + 63 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_z49_0]
  exact hPK_z49_1
private def cML_v49 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_v49 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem hMF_v49 : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem hsB_v49 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem hML_v49 : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_v49 := by decide +kernel
private theorem hRL_v49 : buildRInf 0 60 200 1 = rIL_v49 := by decide +kernel
private theorem hTS_v49 : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := by decide +kernel
private theorem hTR_v49_0 : triRankChunk 36 14 14 5 50 0 0 = 28020 := by decide +kernel
private theorem hTR_v49 : triRankFastB 36 49 14 14 5 = 28020 := by
  apply triRankFastB_of_chunk
  exact hTR_v49_0
private theorem hPK_v49_0 : pluckerChunk 49 14 14 5 63 0 7 cML_v49 rIL_v49 60 40 37 0 0 = (61270, 538967) := by decide +kernel
private theorem hPK_v49_1 : pluckerChunk 49 14 14 5 63 0 7 cML_v49 rIL_v49 60 37 0 61270 538967 = (71782, 865907) := by decide +kernel
private theorem hPK_v49 : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk hMF_v49 hsB_v49 hML_v49 hRL_v49
  rw [show 14 + 63 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_v49_0]
  exact hPK_v49_1

theorem checked49_2601 : proved 2601 2900 device49 := by
  change skewCheck 2601 2900 99 0 ⟨36, 49, 14, 14, 5, 0, 109⟩ = true
  exact skewCheck_of_vals hTS_v49 hTR_v49 hPK_z49 hPK_v49 (by decide +kernel)


end Koala7039.Projection
