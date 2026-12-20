import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet24 : Device := ⟨⟨99, 135, 41, 41, 15, 14, 149⟩, 8500000, 15⟩

private def cML_z24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_z24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424]
private theorem hMF_z24 : cFastB 41 41 15 176 41 41 = 432 := by decide +kernel
private theorem hsB_z24 : Nat.sqrt 432 = 20 := by decide +kernel
private theorem hML_z24 : buildCMid 41 41 15 176 (nmin (135 + 1) 41) 0 = cML_z24 := by decide +kernel
private theorem hRL_z24 : buildRInf 15 432 200 1 = rIL_z24 := by decide +kernel
private theorem hPK_z24_0 : pluckerChunk 135 41 41 15 176 15 20 cML_z24 rIL_z24 432 40 177 0 0 = (602171, 11523947) := by decide +kernel
private theorem hPK_z24_1 : pluckerChunk 135 41 41 15 176 15 20 cML_z24 rIL_z24 432 40 137 602171 11523947 = (1918249, 61344726) := by decide +kernel
private theorem hPK_z24_2 : pluckerChunk 135 41 41 15 176 15 20 cML_z24 rIL_z24 432 40 97 1918249 61344726 = (2545209, 109105505) := by decide +kernel
private theorem hPK_z24_3 : pluckerChunk 135 41 41 15 176 15 20 cML_z24 rIL_z24 432 40 57 2545209 109105505 = (2610143, 116130482) := by decide +kernel
private theorem hPK_z24_4 : pluckerChunk 135 41 41 15 176 15 20 cML_z24 rIL_z24 432 40 17 2610143 116130482 = (2610143, 116130482) := by decide +kernel
private theorem hPK_z24_5 : pluckerChunk 135 41 41 15 176 15 20 cML_z24 rIL_z24 432 17 0 2610143 116130482 = (2610143, 116130482) := by decide +kernel
private theorem hPK_z24 : pluckerUGFast 135 41 41 15 176 15 = (2610143, 116130482) := by
  apply pluckerUGFast_of_chunk hMF_z24 hsB_z24 hML_z24 hRL_z24
  rw [show 41 + 176 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_z24_0]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_z24_1]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_z24_2]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_z24_3]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_z24_4]
  exact hPK_z24_5
private def cML_v24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_v24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414]
private theorem hMF_v24 : cFastB 41 41 15 176 41 41 = 432 := by decide +kernel
private theorem hsB_v24 : Nat.sqrt 432 = 20 := by decide +kernel
private theorem hML_v24 : buildCMid 41 41 15 176 (nmin (135 + 1) 41) 0 = cML_v24 := by decide +kernel
private theorem hRL_v24 : buildRInf 14 432 200 1 = rIL_v24 := by decide +kernel
private theorem hTS_v24 : triStatsFast 135 41 41 15 = (49896, 3861720, 1283160) := by decide +kernel
private theorem hTR_v24_0 : triRankChunk 99 41 41 15 80 56 0 = 492347 := by decide +kernel
private theorem hTR_v24_1 : triRankChunk 99 41 41 15 56 0 492347 = 1449371 := by decide +kernel
private theorem hTR_v24 : triRankFastB 99 135 41 41 15 = 1449371 := by
  apply triRankFastB_of_chunk
  rw [show 135 + 1 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_v24_0]
  exact hTR_v24_1
private theorem hPK_v24_0 : pluckerChunk 135 41 41 15 176 14 20 cML_v24 rIL_v24 432 40 177 0 0 = (608051, 11028045) := by decide +kernel
private theorem hPK_v24_1 : pluckerChunk 135 41 41 15 176 14 20 cML_v24 rIL_v24 432 40 137 608051 11028045 = (1943315, 60116682) := by decide +kernel
private theorem hPK_v24_2 : pluckerChunk 135 41 41 15 176 14 20 cML_v24 rIL_v24 432 40 97 1943315 60116682 = (2589755, 108679116) := by decide +kernel
private theorem hPK_v24_3 : pluckerChunk 135 41 41 15 176 14 20 cML_v24 rIL_v24 432 40 57 2589755 108679116 = (2663204, 116556107) := by decide +kernel
private theorem hPK_v24_4 : pluckerChunk 135 41 41 15 176 14 20 cML_v24 rIL_v24 432 40 17 2663204 116556107 = (2663204, 116556107) := by decide +kernel
private theorem hPK_v24_5 : pluckerChunk 135 41 41 15 176 14 20 cML_v24 rIL_v24 432 17 0 2663204 116556107 = (2663204, 116556107) := by decide +kernel
private theorem hPK_v24 : pluckerUGFast 135 41 41 15 176 14 = (2663204, 116556107) := by
  apply pluckerUGFast_of_chunk hMF_v24 hsB_v24 hML_v24 hRL_v24
  rw [show 41 + 176 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_v24_0]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_v24_1]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_v24_2]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_v24_3]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_v24_4]
  exact hPK_v24_5

theorem entry24_2901 : proved 2901 3200 sheet24 := by
  change skewCheck 2901 3200 8500000 15 ⟨99, 135, 41, 41, 15, 14, 149⟩ = true
  exact skewCheck_of_vals hTS_v24 hTR_v24 hPK_z24 hPK_v24 (by decide +kernel)

def sheet52 : Device := ⟨⟨76, 104, 32, 32, 13, 22, 137⟩, 319, 0⟩

private def cML_z52 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_z52 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272]
private theorem hMF_z52 : cFastB 32 32 13 136 32 32 = 280 := by decide +kernel
private theorem hsB_z52 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_z52 : buildCMid 32 32 13 136 (nmin (104 + 1) 32) 0 = cML_z52 := by decide +kernel
private theorem hRL_z52 : buildRInf 0 280 200 1 = rIL_z52 := by decide +kernel
private theorem hPK_z52_0 : pluckerChunk 104 32 32 13 136 0 16 cML_z52 rIL_z52 280 40 128 0 0 = (466816, 2073903) := by decide +kernel
private theorem hPK_z52_1 : pluckerChunk 104 32 32 13 136 0 16 cML_z52 rIL_z52 280 40 88 466816 2073903 = (1190833, 18397608) := by decide +kernel
private theorem hPK_z52_2 : pluckerChunk 104 32 32 13 136 0 16 cML_z52 rIL_z52 280 40 48 1190833 18397608 = (1476229, 35037258) := by decide +kernel
private theorem hPK_z52_3 : pluckerChunk 104 32 32 13 136 0 16 cML_z52 rIL_z52 280 40 8 1476229 35037258 = (1487161, 35996861) := by decide +kernel
private theorem hPK_z52_4 : pluckerChunk 104 32 32 13 136 0 16 cML_z52 rIL_z52 280 8 0 1487161 35996861 = (1487161, 35996861) := by decide +kernel
private theorem hPK_z52 : pluckerUGFast 104 32 32 13 136 0 = (1487161, 35996861) := by
  apply pluckerUGFast_of_chunk hMF_z52 hsB_z52 hML_z52 hRL_z52
  rw [show 32 + 136 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_z52_0]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_z52_1]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_z52_2]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_z52_3]
  exact hPK_z52_4
private def cML_v52 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_v52 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem hMF_v52 : cFastB 32 32 13 136 32 32 = 280 := by decide +kernel
private theorem hsB_v52 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_v52 : buildCMid 32 32 13 136 (nmin (104 + 1) 32) 0 = cML_v52 := by decide +kernel
private theorem hRL_v52 : buildRInf 22 280 200 1 = rIL_v52 := by decide +kernel
private theorem hTS_v52 : triStatsFast 104 32 32 13 = (24920, 1488270, 506345) := by decide +kernel
private theorem hTR_v52_0 : triRankChunk 76 32 32 13 80 25 0 = 400747 := by decide +kernel
private theorem hTR_v52_1 : triRankChunk 76 32 32 13 25 0 400747 = 552955 := by decide +kernel
private theorem hTR_v52 : triRankFastB 76 104 32 32 13 = 552955 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_v52_0]
  exact hTR_v52_1
private theorem hPK_v52_0 : pluckerChunk 104 32 32 13 136 22 16 cML_v52 rIL_v52 280 40 128 0 0 = (344075, 9380854) := by decide +kernel
private theorem hPK_v52_1 : pluckerChunk 104 32 32 13 136 22 16 cML_v52 rIL_v52 280 40 88 344075 9380854 = (734675, 29188454) := by decide +kernel
private theorem hPK_v52_2 : pluckerChunk 104 32 32 13 136 22 16 cML_v52 rIL_v52 280 40 48 734675 29188454 = (768545, 31949941) := by decide +kernel
private theorem hPK_v52_3 : pluckerChunk 104 32 32 13 136 22 16 cML_v52 rIL_v52 280 40 8 768545 31949941 = (768545, 31949941) := by decide +kernel
private theorem hPK_v52_4 : pluckerChunk 104 32 32 13 136 22 16 cML_v52 rIL_v52 280 8 0 768545 31949941 = (768545, 31949941) := by decide +kernel
private theorem hPK_v52 : pluckerUGFast 104 32 32 13 136 22 = (768545, 31949941) := by
  apply pluckerUGFast_of_chunk hMF_v52 hsB_v52 hML_v52 hRL_v52
  rw [show 32 + 136 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_v52_0]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_v52_1]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_v52_2]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_v52_3]
  exact hPK_v52_4

theorem entry52_2341 : proved 2341 2600 sheet52 := by
  change skewCheck 2341 2600 319 0 ⟨76, 104, 32, 32, 13, 22, 137⟩ = true
  exact skewCheck_of_vals hTS_v52 hTR_v52 hPK_z52 hPK_v52 (by decide +kernel)

def sheet80 : Device := ⟨⟨69, 94, 30, 30, 13, 5, 95⟩, 179, 2⟩

private def cML_z80 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_z80 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247]
private theorem hMF_z80 : cFastB 30 30 13 124 30 30 = 252 := by decide +kernel
private theorem hsB_z80 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_z80 : buildCMid 30 30 13 124 (nmin (94 + 1) 30) 0 = cML_z80 := by decide +kernel
private theorem hRL_z80 : buildRInf 2 252 200 1 = rIL_z80 := by decide +kernel
private theorem hPK_z80_0 : pluckerChunk 94 30 30 13 124 2 15 cML_z80 rIL_z80 252 40 114 0 0 = (384711, 2656824) := by decide +kernel
private theorem hPK_z80_1 : pluckerChunk 94 30 30 13 124 2 15 cML_z80 rIL_z80 252 40 74 384711 2656824 = (879072, 16641187) := by decide +kernel
private theorem hPK_z80_2 : pluckerChunk 94 30 30 13 124 2 15 cML_z80 rIL_z80 252 40 34 879072 16641187 = (992458, 23604354) := by decide +kernel
private theorem hPK_z80_3 : pluckerChunk 94 30 30 13 124 2 15 cML_z80 rIL_z80 252 34 0 992458 23604354 = (992458, 23604354) := by decide +kernel
private theorem hPK_z80 : pluckerUGFast 94 30 30 13 124 2 = (992458, 23604354) := by
  apply pluckerUGFast_of_chunk hMF_z80 hsB_z80 hML_z80 hRL_z80
  rw [show 30 + 124 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_z80_0]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_z80_1]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_z80_2]
  exact hPK_z80_3
private def cML_v80 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_v80 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244]
private theorem hMF_v80 : cFastB 30 30 13 124 30 30 = 252 := by decide +kernel
private theorem hsB_v80 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_v80 : buildCMid 30 30 13 124 (nmin (94 + 1) 30) 0 = cML_v80 := by decide +kernel
private theorem hRL_v80 : buildRInf 5 252 200 1 = rIL_v80 := by decide +kernel
private theorem hTS_v80 : triStatsFast 94 30 30 13 = (20160, 1093281, 386162) := by decide +kernel
private theorem hTR_v80_0 : triRankChunk 69 30 30 13 80 15 0 = 366674 := by decide +kernel
private theorem hTR_v80_1 : triRankChunk 69 30 30 13 15 0 366674 = 406399 := by decide +kernel
private theorem hTR_v80 : triRankFastB 69 94 30 30 13 = 406399 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_v80_0]
  exact hTR_v80_1
private theorem hPK_v80_0 : pluckerChunk 94 30 30 13 124 5 15 cML_v80 rIL_v80 252 40 114 0 0 = (367230, 3772746) := by decide +kernel
private theorem hPK_v80_1 : pluckerChunk 94 30 30 13 124 5 15 cML_v80 rIL_v80 252 40 74 367230 3772746 = (805186, 18483558) := by decide +kernel
private theorem hPK_v80_2 : pluckerChunk 94 30 30 13 124 5 15 cML_v80 rIL_v80 252 40 34 805186 18483558 = (878992, 23325247) := by decide +kernel
private theorem hPK_v80_3 : pluckerChunk 94 30 30 13 124 5 15 cML_v80 rIL_v80 252 34 0 878992 23325247 = (878992, 23325247) := by decide +kernel
private theorem hPK_v80 : pluckerUGFast 94 30 30 13 124 5 = (878992, 23325247) := by
  apply pluckerUGFast_of_chunk hMF_v80 hsB_v80 hML_v80 hRL_v80
  rw [show 30 + 124 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_v80_0]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_v80_1]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_v80_2]
  exact hPK_v80_3

theorem entry80_2031 : proved 2031 2340 sheet80 := by
  change skewCheck 2031 2340 179 2 ⟨69, 94, 30, 30, 13, 5, 95⟩ = true
  exact skewCheck_of_vals hTS_v80 hTR_v80 hPK_z80 hPK_v80 (by decide +kernel)

def sheet108 : Device := ⟨⟨60, 82, 25, 25, 10, 5, 93⟩, 179, 2⟩

private def cML_z108 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_z108 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem hMF_z108 : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem hsB_z108 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem hML_z108 : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_z108 := by decide +kernel
private theorem hRL_z108 : buildRInf 2 176 200 1 = rIL_z108 := by decide +kernel
private theorem hPK_z108_0 : pluckerChunk 82 25 25 10 107 2 13 cML_z108 rIL_z108 176 40 92 0 0 = (265065, 2161607) := by decide +kernel
private theorem hPK_z108_1 : pluckerChunk 82 25 25 10 107 2 13 cML_z108 rIL_z108 176 40 52 265065 2161607 = (503480, 9953970) := by decide +kernel
private theorem hPK_z108_2 : pluckerChunk 82 25 25 10 107 2 13 cML_z108 rIL_z108 176 40 12 503480 9953970 = (523246, 11189361) := by decide +kernel
private theorem hPK_z108_3 : pluckerChunk 82 25 25 10 107 2 13 cML_z108 rIL_z108 176 12 0 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem hPK_z108 : pluckerUGFast 82 25 25 10 107 2 = (523246, 11189361) := by
  apply pluckerUGFast_of_chunk hMF_z108 hsB_z108 hML_z108 hRL_z108
  rw [show 25 + 107 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_z108_0]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_z108_1]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_z108_2]
  exact hPK_z108_3
private def cML_v108 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_v108 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165]
private theorem hMF_v108 : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem hsB_v108 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem hML_v108 : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_v108 := by decide +kernel
private theorem hRL_v108 : buildRInf 5 176 200 1 = rIL_v108 := by decide +kernel
private theorem hTS_v108 : triStatsFast 82 25 25 10 = (12408, 583528, 196130) := by decide +kernel
private theorem hTR_v108_0 : triRankChunk 60 25 25 10 80 3 0 = 218201 := by decide +kernel
private theorem hTR_v108_1 : triRankChunk 60 25 25 10 3 0 218201 = 218786 := by decide +kernel
private theorem hTR_v108 : triRankFastB 60 82 25 25 10 = 218786 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_v108_0]
  exact hTR_v108_1
private theorem hPK_v108_0 : pluckerChunk 82 25 25 10 107 5 13 cML_v108 rIL_v108 176 40 92 0 0 = (249204, 2945577) := by decide +kernel
private theorem hPK_v108_1 : pluckerChunk 82 25 25 10 107 5 13 cML_v108 rIL_v108 176 40 52 249204 2945577 = (450329, 10472586) := by decide +kernel
private theorem hPK_v108_2 : pluckerChunk 82 25 25 10 107 5 13 cML_v108 rIL_v108 176 40 12 450329 10472586 = (458704, 11032583) := by decide +kernel
private theorem hPK_v108_3 : pluckerChunk 82 25 25 10 107 5 13 cML_v108 rIL_v108 176 12 0 458704 11032583 = (458704, 11032583) := by decide +kernel
private theorem hPK_v108 : pluckerUGFast 82 25 25 10 107 5 = (458704, 11032583) := by
  apply pluckerUGFast_of_chunk hMF_v108 hsB_v108 hML_v108 hRL_v108
  rw [show 25 + 107 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_v108_0]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_v108_1]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_v108_2]
  exact hPK_v108_3

theorem entry108_2601 : proved 2601 2750 sheet108 := by
  change skewCheck 2601 2750 179 2 ⟨60, 82, 25, 25, 10, 5, 93⟩ = true
  exact skewCheck_of_vals hTS_v108 hTR_v108 hPK_z108 hPK_v108 (by decide +kernel)

def sheet136 : Device := ⟨⟨52, 71, 21, 21, 8, 7, 79⟩, 319, 0⟩

private def cML_z136 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_z136 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem hMF_z136 : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem hsB_z136 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem hML_z136 : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_z136 := by decide +kernel
private theorem hRL_z136 : buildRInf 0 126 200 1 = rIL_z136 := by decide +kernel
private theorem hPK_z136_0 : pluckerChunk 71 21 21 8 92 0 11 cML_z136 rIL_z136 126 40 73 0 0 = (184643, 1215240) := by decide +kernel
private theorem hPK_z136_1 : pluckerChunk 71 21 21 8 92 0 11 cML_z136 rIL_z136 126 40 33 184643 1215240 = (310802, 5140646) := by decide +kernel
private theorem hPK_z136_2 : pluckerChunk 71 21 21 8 92 0 11 cML_z136 rIL_z136 126 33 0 310802 5140646 = (313918, 5326452) := by decide +kernel
private theorem hPK_z136 : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := by
  apply pluckerUGFast_of_chunk hMF_z136 hsB_z136 hML_z136 hRL_z136
  rw [show 21 + 92 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_z136_0]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_z136_1]
  exact hPK_z136_2
private def cML_v136 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_v136 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112]
private theorem hMF_v136 : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem hsB_v136 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem hML_v136 : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_v136 := by decide +kernel
private theorem hRL_v136 : buildRInf 7 126 200 1 = rIL_v136 := by decide +kernel
private theorem hTS_v136 : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem hTR_v136_0 : triRankChunk 52 21 21 8 72 0 0 = 119474 := by decide +kernel
private theorem hTR_v136 : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  exact hTR_v136_0
private theorem hPK_v136_0 : pluckerChunk 71 21 21 8 92 7 11 cML_v136 rIL_v136 126 40 73 0 0 = (153196, 2374299) := by decide +kernel
private theorem hPK_v136_1 : pluckerChunk 71 21 21 8 92 7 11 cML_v136 rIL_v136 126 40 33 153196 2374299 = (222027, 5137194) := by decide +kernel
private theorem hPK_v136_2 : pluckerChunk 71 21 21 8 92 7 11 cML_v136 rIL_v136 126 33 0 222027 5137194 = (222027, 5137194) := by decide +kernel
private theorem hPK_v136 : pluckerUGFast 71 21 21 8 92 7 = (222027, 5137194) := by
  apply pluckerUGFast_of_chunk hMF_v136 hsB_v136 hML_v136 hRL_v136
  rw [show 21 + 92 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_v136_0]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_v136_1]
  exact hPK_v136_2

theorem entry136_2751 : proved 2751 2900 sheet136 := by
  change skewCheck 2751 2900 319 0 ⟨52, 71, 21, 21, 8, 7, 79⟩ = true
  exact skewCheck_of_vals hTS_v136 hTR_v136 hPK_z136 hPK_v136 (by decide +kernel)

def sheet164 : Device := ⟨⟨42, 57, 17, 17, 6, 3, 82⟩, 319, 0⟩

private def cML_z164 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_z164 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem hMF_z164 : cFastB 17 17 6 74 17 17 = 84 := by decide +kernel
private theorem hsB_z164 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem hML_z164 : buildCMid 17 17 6 74 (nmin (57 + 1) 17) 0 = cML_z164 := by decide +kernel
private theorem hRL_z164 : buildRInf 0 84 200 1 = rIL_z164 := by decide +kernel
private theorem hPK_z164_0 : pluckerChunk 57 17 17 6 74 0 9 cML_z164 rIL_z164 84 40 51 0 0 = (100890, 796901) := by decide +kernel
private theorem hPK_z164_1 : pluckerChunk 57 17 17 6 74 0 9 cML_z164 rIL_z164 84 40 11 100890 796901 = (135180, 1859713) := by decide +kernel
private theorem hPK_z164_2 : pluckerChunk 57 17 17 6 74 0 9 cML_z164 rIL_z164 84 11 0 135180 1859713 = (135180, 1859713) := by decide +kernel
private theorem hPK_z164 : pluckerUGFast 57 17 17 6 74 0 = (135180, 1859713) := by
  apply pluckerUGFast_of_chunk hMF_z164 hsB_z164 hML_z164 hRL_z164
  rw [show 17 + 74 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z164_0]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z164_1]
  exact hPK_z164_2
private def cML_v164 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_v164 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82]
private theorem hMF_v164 : cFastB 17 17 6 74 17 17 = 84 := by decide +kernel
private theorem hsB_v164 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem hML_v164 : buildCMid 17 17 6 74 (nmin (57 + 1) 17) 0 = cML_v164 := by decide +kernel
private theorem hRL_v164 : buildRInf 3 84 200 1 = rIL_v164 := by decide +kernel
private theorem hTS_v164 : triStatsFast 57 17 17 6 = (4158, 135506, 43708) := by decide +kernel
private theorem hTR_v164_0 : triRankChunk 42 17 17 6 58 0 0 = 52359 := by decide +kernel
private theorem hTR_v164 : triRankFastB 42 57 17 17 6 = 52359 := by
  apply triRankFastB_of_chunk
  exact hTR_v164_0
private theorem hPK_v164_0 : pluckerChunk 57 17 17 6 74 3 9 cML_v164 rIL_v164 84 40 51 0 0 = (89017, 1086599) := by decide +kernel
private theorem hPK_v164_1 : pluckerChunk 57 17 17 6 74 3 9 cML_v164 rIL_v164 84 40 11 89017 1086599 = (110047, 1828447) := by decide +kernel
private theorem hPK_v164_2 : pluckerChunk 57 17 17 6 74 3 9 cML_v164 rIL_v164 84 11 0 110047 1828447 = (110047, 1828447) := by decide +kernel
private theorem hPK_v164 : pluckerUGFast 57 17 17 6 74 3 = (110047, 1828447) := by
  apply pluckerUGFast_of_chunk hMF_v164 hsB_v164 hML_v164 hRL_v164
  rw [show 17 + 74 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v164_0]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v164_1]
  exact hPK_v164_2

theorem entry164_2751 : proved 2751 2900 sheet164 := by
  change skewCheck 2751 2900 319 0 ⟨42, 57, 17, 17, 6, 3, 82⟩ = true
  exact skewCheck_of_vals hTS_v164 hTR_v164 hPK_z164 hPK_v164 (by decide +kernel)

def sheet192 : Device := ⟨⟨36, 49, 15, 15, 6, 1, 49⟩, 139, 0⟩

private def cML_z192 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_z192 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem hMF_z192 : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem hsB_z192 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_z192 : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_z192 := by decide +kernel
private theorem hRL_z192 : buildRInf 0 70 200 1 = rIL_z192 := by decide +kernel
private theorem hPK_z192_0 : pluckerChunk 49 15 15 6 64 0 8 cML_z192 rIL_z192 70 40 39 0 0 = (70158, 583307) := by decide +kernel
private theorem hPK_z192_1 : pluckerChunk 49 15 15 6 64 0 8 cML_z192 rIL_z192 70 39 0 70158 583307 = (83574, 986505) := by decide +kernel
private theorem hPK_z192 : pluckerUGFast 49 15 15 6 64 0 = (83574, 986505) := by
  apply pluckerUGFast_of_chunk hMF_z192 hsB_z192 hML_z192 hRL_z192
  rw [show 15 + 64 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_z192_0]
  exact hPK_z192_1
private def cML_v192 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_v192 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_v192 : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem hsB_v192 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_v192 : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_v192 := by decide +kernel
private theorem hRL_v192 : buildRInf 1 70 200 1 = rIL_v192 := by decide +kernel
private theorem hTS_v192 : triStatsFast 49 15 15 6 = (2975, 83615, 28000) := by decide +kernel
private theorem hTR_v192_0 : triRankChunk 36 15 15 6 50 0 0 = 31933 := by decide +kernel
private theorem hTR_v192 : triRankFastB 36 49 15 15 6 = 31933 := by
  apply triRankFastB_of_chunk
  exact hTR_v192_0
private theorem hPK_v192_0 : pluckerChunk 49 15 15 6 64 1 8 cML_v192 rIL_v192 70 40 39 0 0 = (66178, 653694) := by decide +kernel
private theorem hPK_v192_1 : pluckerChunk 49 15 15 6 64 1 8 cML_v192 rIL_v192 70 39 0 66178 653694 = (76510, 981611) := by decide +kernel
private theorem hPK_v192 : pluckerUGFast 49 15 15 6 64 1 = (76510, 981611) := by
  apply pluckerUGFast_of_chunk hMF_v192 hsB_v192 hML_v192 hRL_v192
  rw [show 15 + 64 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_v192_0]
  exact hPK_v192_1

theorem entry192_3201 : proved 3201 3429 sheet192 := by
  change skewCheck 3201 3429 139 0 ⟨36, 49, 15, 15, 6, 1, 49⟩ = true
  exact skewCheck_of_vals hTS_v192 hTR_v192 hPK_z192 hPK_v192 (by decide +kernel)

def sheet220 : Device := ⟨⟨31, 42, 12, 12, 5, 0, 117⟩, 139, 0⟩

private def cML_z220 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_z220 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_z220 : cFastB 12 12 5 54 12 12 = 48 := by decide +kernel
private theorem hsB_z220 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem hML_z220 : buildCMid 12 12 5 54 (nmin (42 + 1) 12) 0 = cML_z220 := by decide +kernel
private theorem hRL_z220 : buildRInf 0 48 200 1 = rIL_z220 := by decide +kernel
private theorem hPK_z220_0 : pluckerChunk 42 12 12 5 54 0 6 cML_z220 rIL_z220 48 40 26 0 0 = (39649, 356679) := by decide +kernel
private theorem hPK_z220_1 : pluckerChunk 42 12 12 5 54 0 6 cML_z220 rIL_z220 48 26 0 39649 356679 = (42428, 441579) := by decide +kernel
private theorem hPK_z220 : pluckerUGFast 42 12 12 5 54 0 = (42428, 441579) := by
  apply pluckerUGFast_of_chunk hMF_z220 hsB_z220 hML_z220 hRL_z220
  rw [show 12 + 54 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_z220_0]
  exact hPK_z220_1
private def cML_v220 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_v220 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_v220 : cFastB 12 12 5 54 12 12 = 48 := by decide +kernel
private theorem hsB_v220 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem hML_v220 : buildCMid 12 12 5 54 (nmin (42 + 1) 12) 0 = cML_v220 := by decide +kernel
private theorem hRL_v220 : buildRInf 0 48 200 1 = rIL_v220 := by decide +kernel
private theorem hTS_v220 : triStatsFast 42 12 12 5 = (1776, 42428, 13409) := by decide +kernel
private theorem hTR_v220_0 : triRankChunk 31 12 12 5 43 0 0 = 16755 := by decide +kernel
private theorem hTR_v220 : triRankFastB 31 42 12 12 5 = 16755 := by
  apply triRankFastB_of_chunk
  exact hTR_v220_0
private theorem hPK_v220_0 : pluckerChunk 42 12 12 5 54 0 6 cML_v220 rIL_v220 48 40 26 0 0 = (39649, 356679) := by decide +kernel
private theorem hPK_v220_1 : pluckerChunk 42 12 12 5 54 0 6 cML_v220 rIL_v220 48 26 0 39649 356679 = (42428, 441579) := by decide +kernel
private theorem hPK_v220 : pluckerUGFast 42 12 12 5 54 0 = (42428, 441579) := by
  apply pluckerUGFast_of_chunk hMF_v220 hsB_v220 hML_v220 hRL_v220
  rw [show 12 + 54 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_v220_0]
  exact hPK_v220_1

theorem entry220_2751 : proved 2751 2900 sheet220 := by
  change skewCheck 2751 2900 139 0 ⟨31, 42, 12, 12, 5, 0, 117⟩ = true
  exact skewCheck_of_vals hTS_v220 hTR_v220 hPK_z220 hPK_v220 (by decide +kernel)


end Koala7039.Projection.Cases
