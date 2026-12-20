import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet26 : Device := ⟨⟨96, 132, 36, 36, 14, 22, 327⟩, 25000000, 14⟩

private def cML_z26 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 254, 267, 279, 290, 300, 309, 317, 324, 330, 335, 339, 342, 344]
private def rIL_z26 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335]
private theorem hMF_z26 : cFastB 36 36 14 168 36 36 = 345 := by decide +kernel
private theorem hsB_z26 : Nat.sqrt 345 = 18 := by decide +kernel
private theorem hML_z26 : buildCMid 36 36 14 168 (nmin (132 + 1) 36) 0 = cML_z26 := by decide +kernel
private theorem hRL_z26 : buildRInf 14 345 200 1 = rIL_z26 := by decide +kernel
private theorem hPK_z26_0 : pluckerChunk 132 36 36 14 168 14 18 cML_z26 rIL_z26 345 40 164 0 0 = (575639, 10612377) := by decide +kernel
private theorem hPK_z26_1 : pluckerChunk 132 36 36 14 168 14 18 cML_z26 rIL_z26 345 40 124 575639 10612377 = (1575928, 51541197) := by decide +kernel
private theorem hPK_z26_2 : pluckerChunk 132 36 36 14 168 14 18 cML_z26 rIL_z26 345 40 84 1575928 51541197 = (2024229, 86933174) := by decide +kernel
private theorem hPK_z26_3 : pluckerChunk 132 36 36 14 168 14 18 cML_z26 rIL_z26 345 40 44 2024229 86933174 = (2055893, 90417343) := by decide +kernel
private theorem hPK_z26_4 : pluckerChunk 132 36 36 14 168 14 18 cML_z26 rIL_z26 345 40 4 2055893 90417343 = (2055893, 90417343) := by decide +kernel
private theorem hPK_z26_5 : pluckerChunk 132 36 36 14 168 14 18 cML_z26 rIL_z26 345 4 0 2055893 90417343 = (2055893, 90417343) := by decide +kernel
private theorem hPK_z26 : pluckerUGFast 132 36 36 14 168 14 = (2055893, 90417343) := by
  apply pluckerUGFast_of_chunk hMF_z26 hsB_z26 hML_z26 hRL_z26
  rw [show 36 + 168 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_z26_0]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_z26_1]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_z26_2]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_z26_3]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_z26_4]
  exact hPK_z26_5
private def cML_v26 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 254, 267, 279, 290, 300, 309, 317, 324, 330, 335, 339, 342, 344]
private def rIL_v26 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331]
private theorem hMF_v26 : cFastB 36 36 14 168 36 36 = 345 := by decide +kernel
private theorem hsB_v26 : Nat.sqrt 345 = 18 := by decide +kernel
private theorem hML_v26 : buildCMid 36 36 14 168 (nmin (132 + 1) 36) 0 = cML_v26 := by decide +kernel
private theorem hRL_v26 : buildRInf 22 345 200 1 = rIL_v26 := by decide +kernel
private theorem hTS_v26 : triStatsFast 132 36 36 14 = (39675, 2964815, 905855) := by decide +kernel
private theorem hTR_v26_0 : triRankChunk 96 36 36 14 80 53 0 = 378290 := by decide +kernel
private theorem hTR_v26_1 : triRankChunk 96 36 36 14 53 0 378290 = 1125675 := by decide +kernel
private theorem hTR_v26 : triRankFastB 96 132 36 36 14 = 1125675 := by
  apply triRankFastB_of_chunk
  rw [show 132 + 1 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_v26_0]
  exact hTR_v26_1
private theorem hPK_v26_0 : pluckerChunk 132 36 36 14 168 22 18 cML_v26 rIL_v26 345 40 164 0 0 = (529635, 14014029) := by decide +kernel
private theorem hPK_v26_1 : pluckerChunk 132 36 36 14 168 22 18 cML_v26 rIL_v26 345 40 124 529635 14014029 = (1416895, 57418029) := by decide +kernel
private theorem hPK_v26_2 : pluckerChunk 132 36 36 14 168 22 18 cML_v26 rIL_v26 345 40 84 1416895 57418029 = (1752780, 86305918) := by decide +kernel
private theorem hPK_v26_3 : pluckerChunk 132 36 36 14 168 22 18 cML_v26 rIL_v26 345 40 44 1752780 86305918 = (1759734, 87123054) := by decide +kernel
private theorem hPK_v26_4 : pluckerChunk 132 36 36 14 168 22 18 cML_v26 rIL_v26 345 40 4 1759734 87123054 = (1759734, 87123054) := by decide +kernel
private theorem hPK_v26_5 : pluckerChunk 132 36 36 14 168 22 18 cML_v26 rIL_v26 345 4 0 1759734 87123054 = (1759734, 87123054) := by decide +kernel
private theorem hPK_v26 : pluckerUGFast 132 36 36 14 168 22 = (1759734, 87123054) := by
  apply pluckerUGFast_of_chunk hMF_v26 hsB_v26 hML_v26 hRL_v26
  rw [show 36 + 168 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_v26_0]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_v26_1]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_v26_2]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_v26_3]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_v26_4]
  exact hPK_v26_5

theorem entry26_3201 : proved 3201 3429 sheet26 := by
  change skewCheck 3201 3429 25000000 14 ⟨96, 132, 36, 36, 14, 22, 327⟩ = true
  exact skewCheck_of_vals hTS_v26 hTR_v26 hPK_z26 hPK_v26 (by decide +kernel)

def sheet54 : Device := ⟨⟨76, 104, 32, 32, 13, 15, 95⟩, 459, 1⟩

private def cML_z54 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_z54 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem hMF_z54 : cFastB 32 32 13 136 32 32 = 280 := by decide +kernel
private theorem hsB_z54 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_z54 : buildCMid 32 32 13 136 (nmin (104 + 1) 32) 0 = cML_z54 := by decide +kernel
private theorem hRL_z54 : buildRInf 1 280 200 1 = rIL_z54 := by decide +kernel
private theorem hPK_z54_0 : pluckerChunk 104 32 32 13 136 1 16 cML_z54 rIL_z54 280 40 128 0 0 = (460867, 2554436) := by decide +kernel
private theorem hPK_z54_1 : pluckerChunk 104 32 32 13 136 1 16 cML_z54 rIL_z54 280 40 88 460867 2554436 = (1157725, 19843039) := by decide +kernel
private theorem hPK_z54_2 : pluckerChunk 104 32 32 13 136 1 16 cML_z54 rIL_z54 280 40 48 1157725 19843039 = (1414365, 35372311) := by decide +kernel
private theorem hPK_z54_3 : pluckerChunk 104 32 32 13 136 1 16 cML_z54 rIL_z54 280 40 8 1414365 35372311 = (1420770, 35949075) := by decide +kernel
private theorem hPK_z54_4 : pluckerChunk 104 32 32 13 136 1 16 cML_z54 rIL_z54 280 8 0 1420770 35949075 = (1420770, 35949075) := by decide +kernel
private theorem hPK_z54 : pluckerUGFast 104 32 32 13 136 1 = (1420770, 35949075) := by
  apply pluckerUGFast_of_chunk hMF_z54 hsB_z54 hML_z54 hRL_z54
  rw [show 32 + 136 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_z54_0]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_z54_1]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_z54_2]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_z54_3]
  exact hPK_z54_4
private def cML_v54 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_v54 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265]
private theorem hMF_v54 : cFastB 32 32 13 136 32 32 = 280 := by decide +kernel
private theorem hsB_v54 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_v54 : buildCMid 32 32 13 136 (nmin (104 + 1) 32) 0 = cML_v54 := by decide +kernel
private theorem hRL_v54 : buildRInf 15 280 200 1 = rIL_v54 := by decide +kernel
private theorem hTS_v54 : triStatsFast 104 32 32 13 = (24920, 1488270, 506345) := by decide +kernel
private theorem hTR_v54_0 : triRankChunk 76 32 32 13 80 25 0 = 400747 := by decide +kernel
private theorem hTR_v54_1 : triRankChunk 76 32 32 13 25 0 400747 = 552955 := by decide +kernel
private theorem hTR_v54 : triRankFastB 76 104 32 32 13 = 552955 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_v54_0]
  exact hTR_v54_1
private theorem hPK_v54_0 : pluckerChunk 104 32 32 13 136 15 16 cML_v54 rIL_v54 280 40 128 0 0 = (381628, 7731371) := by decide +kernel
private theorem hPK_v54_1 : pluckerChunk 104 32 32 13 136 15 16 cML_v54 rIL_v54 280 40 88 381628 7731371 = (851028, 28499171) := by decide +kernel
private theorem hPK_v54_2 : pluckerChunk 104 32 32 13 136 15 16 cML_v54 rIL_v54 280 40 48 851028 28499171 = (921188, 33842939) := by decide +kernel
private theorem hPK_v54_3 : pluckerChunk 104 32 32 13 136 15 16 cML_v54 rIL_v54 280 40 8 921188 33842939 = (921188, 33842939) := by decide +kernel
private theorem hPK_v54_4 : pluckerChunk 104 32 32 13 136 15 16 cML_v54 rIL_v54 280 8 0 921188 33842939 = (921188, 33842939) := by decide +kernel
private theorem hPK_v54 : pluckerUGFast 104 32 32 13 136 15 = (921188, 33842939) := by
  apply pluckerUGFast_of_chunk hMF_v54 hsB_v54 hML_v54 hRL_v54
  rw [show 32 + 136 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_v54_0]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_v54_1]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_v54_2]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_v54_3]
  exact hPK_v54_4

theorem entry54_2341 : proved 2341 2600 sheet54 := by
  change skewCheck 2341 2600 459 1 ⟨76, 104, 32, 32, 13, 15, 95⟩ = true
  exact skewCheck_of_vals hTS_v54 hTR_v54 hPK_z54 hPK_v54 (by decide +kernel)

def sheet82 : Device := ⟨⟨68, 93, 29, 29, 12, 14, 74⟩, 319, 0⟩

private def cML_z82 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_z82 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225]
private theorem hMF_z82 : cFastB 29 29 12 122 29 29 = 234 := by decide +kernel
private theorem hsB_z82 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem hML_z82 : buildCMid 29 29 12 122 (nmin (93 + 1) 29) 0 = cML_z82 := by decide +kernel
private theorem hRL_z82 : buildRInf 0 234 200 1 = rIL_z82 := by decide +kernel
private theorem hPK_z82_0 : pluckerChunk 93 29 29 12 122 0 15 cML_z82 rIL_z82 234 40 111 0 0 = (377633, 1805281) := by decide +kernel
private theorem hPK_z82_1 : pluckerChunk 93 29 29 12 122 0 15 cML_z82 rIL_z82 234 40 71 377633 1805281 = (865606, 13955832) := by decide +kernel
private theorem hPK_z82_2 : pluckerChunk 93 29 29 12 122 0 15 cML_z82 rIL_z82 234 40 31 865606 13955832 = (994546, 21507059) := by decide +kernel
private theorem hPK_z82_3 : pluckerChunk 93 29 29 12 122 0 15 cML_z82 rIL_z82 234 31 0 994546 21507059 = (994588, 21510846) := by decide +kernel
private theorem hPK_z82 : pluckerUGFast 93 29 29 12 122 0 = (994588, 21510846) := by
  apply pluckerUGFast_of_chunk hMF_z82 hsB_z82 hML_z82 hRL_z82
  rw [show 29 + 122 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_z82_0]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_z82_1]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_z82_2]
  exact hPK_z82_3
private def cML_v82 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_v82 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214]
private theorem hMF_v82 : cFastB 29 29 12 122 29 29 = 234 := by decide +kernel
private theorem hsB_v82 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem hML_v82 : buildCMid 29 29 12 122 (nmin (93 + 1) 29) 0 = cML_v82 := by decide +kernel
private theorem hRL_v82 : buildRInf 14 234 200 1 = rIL_v82 := by decide +kernel
private theorem hTS_v82 : triStatsFast 93 29 29 12 = (18603, 995124, 342849) := by decide +kernel
private theorem hTR_v82_0 : triRankChunk 68 29 29 12 80 14 0 = 336690 := by decide +kernel
private theorem hTR_v82_1 : triRankChunk 68 29 29 12 14 0 336690 = 369255 := by decide +kernel
private theorem hTR_v82 : triRankFastB 68 93 29 29 12 = 369255 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_v82_0]
  exact hTR_v82_1
private theorem hPK_v82_0 : pluckerChunk 93 29 29 12 122 14 15 cML_v82 rIL_v82 234 40 111 0 0 = (301353, 6046439) := by decide +kernel
private theorem hPK_v82_1 : pluckerChunk 93 29 29 12 122 14 15 cML_v82 rIL_v82 234 40 71 301353 6046439 = (589513, 18944518) := by decide +kernel
private theorem hPK_v82_2 : pluckerChunk 93 29 29 12 122 14 15 cML_v82 rIL_v82 234 40 31 589513 18944518 = (605164, 20117001) := by decide +kernel
private theorem hPK_v82_3 : pluckerChunk 93 29 29 12 122 14 15 cML_v82 rIL_v82 234 31 0 605164 20117001 = (605164, 20117001) := by decide +kernel
private theorem hPK_v82 : pluckerUGFast 93 29 29 12 122 14 = (605164, 20117001) := by
  apply pluckerUGFast_of_chunk hMF_v82 hsB_v82 hML_v82 hRL_v82
  rw [show 29 + 122 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_v82_0]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_v82_1]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_v82_2]
  exact hPK_v82_3

theorem entry82_2901 : proved 2901 3200 sheet82 := by
  change skewCheck 2901 3200 319 0 ⟨68, 93, 29, 29, 12, 14, 74⟩ = true
  exact skewCheck_of_vals hTS_v82 hTR_v82 hPK_z82 hPK_v82 (by decide +kernel)

def sheet110 : Device := ⟨⟨59, 81, 23, 23, 8, 3, 131⟩, 8500000, 8⟩

private def cML_z110 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_z110 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132]
private theorem hMF_z110 : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem hsB_z110 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem hML_z110 : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_z110 := by decide +kernel
private theorem hRL_z110 : buildRInf 8 144 200 1 = rIL_z110 := by decide +kernel
private theorem hPK_z110_0 : pluckerChunk 81 23 23 8 104 8 12 cML_z110 rIL_z110 144 40 87 0 0 = (200489, 3212240) := by decide +kernel
private theorem hPK_z110_1 : pluckerChunk 81 23 23 8 104 8 12 cML_z110 rIL_z110 144 40 47 200489 3212240 = (329919, 8710802) := by decide +kernel
private theorem hPK_z110_2 : pluckerChunk 81 23 23 8 104 8 12 cML_z110 rIL_z110 144 40 7 329919 8710802 = (331071, 8794292) := by decide +kernel
private theorem hPK_z110_3 : pluckerChunk 81 23 23 8 104 8 12 cML_z110 rIL_z110 144 7 0 331071 8794292 = (331071, 8794292) := by decide +kernel
private theorem hPK_z110 : pluckerUGFast 81 23 23 8 104 8 = (331071, 8794292) := by
  apply pluckerUGFast_of_chunk hMF_z110 hsB_z110 hML_z110 hRL_z110
  rw [show 23 + 104 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_z110_0]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_z110_1]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_z110_2]
  exact hPK_z110_3
private def cML_v110 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_v110 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138]
private theorem hMF_v110 : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem hsB_v110 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem hML_v110 : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_v110 := by decide +kernel
private theorem hRL_v110 : buildRInf 3 144 200 1 = rIL_v110 := by decide +kernel
private theorem hTS_v110 : triStatsFast 81 23 23 8 = (10152, 467520, 144876) := by decide +kernel
private theorem hTR_v110_0 : triRankChunk 59 23 23 8 80 2 0 = 177067 := by decide +kernel
private theorem hTR_v110_1 : triRankChunk 59 23 23 8 2 0 177067 = 177300 := by decide +kernel
private theorem hTR_v110 : triRankFastB 59 81 23 23 8 = 177300 := by
  apply triRankFastB_of_chunk
  rw [show 81 + 1 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_v110_0]
  exact hTR_v110_1
private theorem hPK_v110_0 : pluckerChunk 81 23 23 8 104 3 12 cML_v110 rIL_v110 144 40 87 0 0 = (222127, 2282207) := by decide +kernel
private theorem hPK_v110_1 : pluckerChunk 81 23 23 8 104 3 12 cML_v110 rIL_v110 144 40 47 222127 2282207 = (391408, 8489267) := by decide +kernel
private theorem hPK_v110_2 : pluckerChunk 81 23 23 8 104 3 12 cML_v110 rIL_v110 144 40 7 391408 8489267 = (399348, 9012820) := by decide +kernel
private theorem hPK_v110_3 : pluckerChunk 81 23 23 8 104 3 12 cML_v110 rIL_v110 144 7 0 399348 9012820 = (399348, 9012820) := by decide +kernel
private theorem hPK_v110 : pluckerUGFast 81 23 23 8 104 3 = (399348, 9012820) := by
  apply pluckerUGFast_of_chunk hMF_v110 hsB_v110 hML_v110 hRL_v110
  rw [show 23 + 104 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_v110_0]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_v110_1]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_v110_2]
  exact hPK_v110_3

theorem entry110_2751 : proved 2751 2900 sheet110 := by
  change skewCheck 2751 2900 8500000 8 ⟨59, 81, 23, 23, 8, 3, 131⟩ = true
  exact skewCheck_of_vals hTS_v110 hTR_v110 hPK_z110 hPK_v110 (by decide +kernel)

def sheet138 : Device := ⟨⟨52, 71, 21, 21, 9, 5, 82⟩, 179, 1⟩

private def cML_z138 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_z138 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem hMF_z138 : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem hsB_z138 : Nat.sqrt 130 = 11 := by decide +kernel
private theorem hML_z138 : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_z138 := by decide +kernel
private theorem hRL_z138 : buildRInf 1 130 200 1 = rIL_z138 := by decide +kernel
private theorem hPK_z138_0 : pluckerChunk 71 21 21 9 92 1 11 cML_z138 rIL_z138 130 40 73 0 0 = (183950, 1468942) := by decide +kernel
private theorem hPK_z138_1 : pluckerChunk 71 21 21 9 92 1 11 cML_z138 rIL_z138 130 40 33 183950 1468942 = (302365, 5368656) := by decide +kernel
private theorem hPK_z138_2 : pluckerChunk 71 21 21 9 92 1 11 cML_z138 rIL_z138 130 33 0 302365 5368656 = (304105, 5475618) := by decide +kernel
private theorem hPK_z138 : pluckerUGFast 71 21 21 9 92 1 = (304105, 5475618) := by
  apply pluckerUGFast_of_chunk hMF_z138 hsB_z138 hML_z138 hRL_z138
  rw [show 21 + 92 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_z138_0]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_z138_1]
  exact hPK_z138_2
private def cML_v138 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_v138 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124]
private theorem hMF_v138 : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem hsB_v138 : Nat.sqrt 130 = 11 := by decide +kernel
private theorem hML_v138 : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_v138 := by decide +kernel
private theorem hRL_v138 : buildRInf 5 130 200 1 = rIL_v138 := by decide +kernel
private theorem hTS_v138 : triStatsFast 71 21 21 9 = (7995, 324350, 106885) := by decide +kernel
private theorem hTR_v138_0 : triRankChunk 52 21 21 9 72 0 0 = 123194 := by decide +kernel
private theorem hTR_v138 : triRankFastB 52 71 21 21 9 = 123194 := by
  apply triRankFastB_of_chunk
  exact hTR_v138_0
private theorem hPK_v138_0 : pluckerChunk 71 21 21 9 92 5 11 cML_v138 rIL_v138 130 40 73 0 0 = (165086, 2178466) := by decide +kernel
private theorem hPK_v138_1 : pluckerChunk 71 21 21 9 92 5 11 cML_v138 rIL_v138 130 40 33 165086 2178466 = (248397, 5363997) := by decide +kernel
private theorem hPK_v138_2 : pluckerChunk 71 21 21 9 92 5 11 cML_v138 rIL_v138 130 33 0 248397 5363997 = (248403, 5364416) := by decide +kernel
private theorem hPK_v138 : pluckerUGFast 71 21 21 9 92 5 = (248403, 5364416) := by
  apply pluckerUGFast_of_chunk hMF_v138 hsB_v138 hML_v138 hRL_v138
  rw [show 21 + 92 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_v138_0]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_v138_1]
  exact hPK_v138_2

theorem entry138_2901 : proved 2901 3200 sheet138 := by
  change skewCheck 2901 3200 179 1 ⟨52, 71, 21, 21, 9, 5, 82⟩ = true
  exact skewCheck_of_vals hTS_v138 hTR_v138 hPK_z138 hPK_v138 (by decide +kernel)

def sheet166 : Device := ⟨⟨42, 57, 17, 17, 7, 2, 70⟩, 139, 0⟩

private def cML_z166 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_z166 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem hMF_z166 : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem hsB_z166 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_z166 : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_z166 := by decide +kernel
private theorem hRL_z166 : buildRInf 0 88 200 1 = rIL_z166 := by decide +kernel
private theorem hPK_z166_0 : pluckerChunk 57 17 17 7 74 0 9 cML_z166 rIL_z166 88 40 51 0 0 = (105270, 817284) := by decide +kernel
private theorem hPK_z166_1 : pluckerChunk 57 17 17 7 74 0 9 cML_z166 rIL_z166 88 40 11 105270 817284 = (141940, 1945571) := by decide +kernel
private theorem hPK_z166_2 : pluckerChunk 57 17 17 7 74 0 9 cML_z166 rIL_z166 88 11 0 141940 1945571 = (141940, 1945571) := by decide +kernel
private theorem hPK_z166 : pluckerUGFast 57 17 17 7 74 0 = (141940, 1945571) := by
  apply pluckerUGFast_of_chunk hMF_z166 hsB_z166 hML_z166 hRL_z166
  rw [show 17 + 74 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z166_0]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z166_1]
  exact hPK_z166_2
private def cML_v166 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_v166 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem hMF_v166 : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem hsB_v166 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_v166 : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_v166 := by decide +kernel
private theorem hRL_v166 : buildRInf 2 88 200 1 = rIL_v166 := by decide +kernel
private theorem hTS_v166 : triStatsFast 57 17 17 7 = (4356, 141988, 46772) := by decide +kernel
private theorem hTR_v166_0 : triRankChunk 42 17 17 7 58 0 0 = 54795 := by decide +kernel
private theorem hTR_v166 : triRankFastB 42 57 17 17 7 = 54795 := by
  apply triRankFastB_of_chunk
  exact hTR_v166_0
private theorem hPK_v166_0 : pluckerChunk 57 17 17 7 74 2 9 cML_v166 rIL_v166 88 40 51 0 0 = (96540, 1042415) := by decide +kernel
private theorem hPK_v166_1 : pluckerChunk 57 17 17 7 74 2 9 cML_v166 rIL_v166 88 40 11 96540 1042415 = (122673, 1927450) := by decide +kernel
private theorem hPK_v166_2 : pluckerChunk 57 17 17 7 74 2 9 cML_v166 rIL_v166 88 11 0 122673 1927450 = (122673, 1927450) := by decide +kernel
private theorem hPK_v166 : pluckerUGFast 57 17 17 7 74 2 = (122673, 1927450) := by
  apply pluckerUGFast_of_chunk hMF_v166 hsB_v166 hML_v166 hRL_v166
  rw [show 17 + 74 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v166_0]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v166_1]
  exact hPK_v166_2

theorem entry166_2751 : proved 2751 2900 sheet166 := by
  change skewCheck 2751 2900 139 0 ⟨42, 57, 17, 17, 7, 2, 70⟩ = true
  exact skewCheck_of_vals hTS_v166 hTR_v166 hPK_z166 hPK_v166 (by decide +kernel)

def sheet194 : Device := ⟨⟨35, 48, 13, 13, 4, 0, 80⟩, 319, 0⟩

private def cML_z194 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 40, 44, 47, 49]
private def rIL_z194 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_z194 : cFastB 13 13 4 61 13 13 = 50 := by decide +kernel
private theorem hsB_z194 : Nat.sqrt 50 = 7 := by decide +kernel
private theorem hML_z194 : buildCMid 13 13 4 61 (nmin (48 + 1) 13) 0 = cML_z194 := by decide +kernel
private theorem hRL_z194 : buildRInf 0 50 200 1 = rIL_z194 := by decide +kernel
private theorem hPK_z194_0 : pluckerChunk 48 13 13 4 61 0 7 cML_z194 rIL_z194 50 40 34 0 0 = (50331, 466717) := by decide +kernel
private theorem hPK_z194_1 : pluckerChunk 48 13 13 4 61 0 7 cML_z194 rIL_z194 50 34 0 50331 466717 = (57373, 691329) := by decide +kernel
private theorem hPK_z194 : pluckerUGFast 48 13 13 4 61 0 = (57373, 691329) := by
  apply pluckerUGFast_of_chunk hMF_z194 hsB_z194 hML_z194 hRL_z194
  rw [show 13 + 61 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_z194_0]
  exact hPK_z194_1
private def cML_v194 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 40, 44, 47, 49]
private def rIL_v194 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_v194 : cFastB 13 13 4 61 13 13 = 50 := by decide +kernel
private theorem hsB_v194 : Nat.sqrt 50 = 7 := by decide +kernel
private theorem hML_v194 : buildCMid 13 13 4 61 (nmin (48 + 1) 13) 0 = cML_v194 := by decide +kernel
private theorem hRL_v194 : buildRInf 0 50 200 1 = rIL_v194 := by decide +kernel
private theorem hTS_v194 : triStatsFast 48 13 13 4 = (2125, 57650, 16700) := by decide +kernel
private theorem hTR_v194_0 : triRankChunk 35 13 13 4 49 0 0 = 22450 := by decide +kernel
private theorem hTR_v194 : triRankFastB 35 48 13 13 4 = 22450 := by
  apply triRankFastB_of_chunk
  exact hTR_v194_0
private theorem hPK_v194_0 : pluckerChunk 48 13 13 4 61 0 7 cML_v194 rIL_v194 50 40 34 0 0 = (50331, 466717) := by decide +kernel
private theorem hPK_v194_1 : pluckerChunk 48 13 13 4 61 0 7 cML_v194 rIL_v194 50 34 0 50331 466717 = (57373, 691329) := by decide +kernel
private theorem hPK_v194 : pluckerUGFast 48 13 13 4 61 0 = (57373, 691329) := by
  apply pluckerUGFast_of_chunk hMF_v194 hsB_v194 hML_v194 hRL_v194
  rw [show 13 + 61 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_v194_0]
  exact hPK_v194_1

theorem entry194_2751 : proved 2751 2900 sheet194 := by
  change skewCheck 2751 2900 319 0 ⟨35, 48, 13, 13, 4, 0, 80⟩ = true
  exact skewCheck_of_vals hTS_v194 hTR_v194 hPK_z194 hPK_v194 (by decide +kernel)

def sheet222 : Device := ⟨⟨30, 41, 11, 11, 4, 0, 163⟩, 319, 0⟩

private def cML_z222 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_z222 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem hMF_z222 : cFastB 11 11 4 52 11 11 = 40 := by decide +kernel
private theorem hsB_z222 : Nat.sqrt 40 = 6 := by decide +kernel
private theorem hML_z222 : buildCMid 11 11 4 52 (nmin (41 + 1) 11) 0 = cML_z222 := by decide +kernel
private theorem hRL_z222 : buildRInf 0 40 200 1 = rIL_z222 := by decide +kernel
private theorem hPK_z222_0 : pluckerChunk 41 11 11 4 52 0 6 cML_z222 rIL_z222 40 40 23 0 0 = (32157, 299934) := by decide +kernel
private theorem hPK_z222_1 : pluckerChunk 41 11 11 4 52 0 6 cML_z222 rIL_z222 40 23 0 32157 299934 = (33765, 350227) := by decide +kernel
private theorem hPK_z222 : pluckerUGFast 41 11 11 4 52 0 = (33765, 350227) := by
  apply pluckerUGFast_of_chunk hMF_z222 hsB_z222 hML_z222 hRL_z222
  rw [show 11 + 52 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_z222_0]
  exact hPK_z222_1
private def cML_v222 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_v222 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem hMF_v222 : cFastB 11 11 4 52 11 11 = 40 := by decide +kernel
private theorem hsB_v222 : Nat.sqrt 40 = 6 := by decide +kernel
private theorem hML_v222 : buildCMid 11 11 4 52 (nmin (41 + 1) 11) 0 = cML_v222 := by decide +kernel
private theorem hRL_v222 : buildRInf 0 40 200 1 = rIL_v222 := by decide +kernel
private theorem hTS_v222 : triStatsFast 41 11 11 4 = (1460, 33800, 9930) := by decide +kernel
private theorem hTR_v222_0 : triRankChunk 30 11 11 4 42 0 0 = 13330 := by decide +kernel
private theorem hTR_v222 : triRankFastB 30 41 11 11 4 = 13330 := by
  apply triRankFastB_of_chunk
  exact hTR_v222_0
private theorem hPK_v222_0 : pluckerChunk 41 11 11 4 52 0 6 cML_v222 rIL_v222 40 40 23 0 0 = (32157, 299934) := by decide +kernel
private theorem hPK_v222_1 : pluckerChunk 41 11 11 4 52 0 6 cML_v222 rIL_v222 40 23 0 32157 299934 = (33765, 350227) := by decide +kernel
private theorem hPK_v222 : pluckerUGFast 41 11 11 4 52 0 = (33765, 350227) := by
  apply pluckerUGFast_of_chunk hMF_v222 hsB_v222 hML_v222 hRL_v222
  rw [show 11 + 52 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_v222_0]
  exact hPK_v222_1

theorem entry222_2751 : proved 2751 2900 sheet222 := by
  change skewCheck 2751 2900 319 0 ⟨30, 41, 11, 11, 4, 0, 163⟩ = true
  exact skewCheck_of_vals hTS_v222 hTR_v222 hPK_z222 hPK_v222 (by decide +kernel)


end Koala7039.Projection.Cases
