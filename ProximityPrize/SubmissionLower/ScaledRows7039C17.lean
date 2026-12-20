import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet17 : Device := ⟨⟨106, 145, 43, 43, 16, 14, 191⟩, 8500000, 16⟩

private def cML_z17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 356, 371, 385, 398, 410, 421, 431, 440, 448, 455, 461, 466, 470, 473, 475]
private def rIL_z17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462]
private theorem hMF_z17 : cFastB 43 43 16 188 43 43 = 476 := by decide +kernel
private theorem hsB_z17 : Nat.sqrt 476 = 21 := by decide +kernel
private theorem hML_z17 : buildCMid 43 43 16 188 (nmin (145 + 1) 43) 0 = cML_z17 := by decide +kernel
private theorem hRL_z17 : buildRInf 16 476 200 1 = rIL_z17 := by decide +kernel
private theorem hPK_z17_0 : pluckerChunk 145 43 43 16 188 16 21 cML_z17 rIL_z17 476 40 191 0 0 = (659256, 13239770) := by decide +kernel
private theorem hPK_z17_1 : pluckerChunk 145 43 43 16 188 16 21 cML_z17 rIL_z17 476 40 151 659256 13239770 = (2285915, 74197144) := by decide +kernel
private theorem hPK_z17_2 : pluckerChunk 145 43 43 16 188 16 21 cML_z17 rIL_z17 476 40 111 2285915 74197144 = (3163075, 140933024) := by decide +kernel
private theorem hPK_z17_3 : pluckerChunk 145 43 43 16 188 16 21 cML_z17 rIL_z17 476 40 71 3163075 140933024 = (3334071, 159702663) := by decide +kernel
private theorem hPK_z17_4 : pluckerChunk 145 43 43 16 188 16 21 cML_z17 rIL_z17 476 40 31 3334071 159702663 = (3334071, 159702663) := by decide +kernel
private theorem hPK_z17_5 : pluckerChunk 145 43 43 16 188 16 21 cML_z17 rIL_z17 476 31 0 3334071 159702663 = (3334071, 159702663) := by decide +kernel
private theorem hPK_z17 : pluckerUGFast 145 43 43 16 188 16 = (3334071, 159702663) := by
  apply pluckerUGFast_of_chunk hMF_z17 hsB_z17 hML_z17 hRL_z17
  rw [show 43 + 188 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_z17_0]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_z17_1]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_z17_2]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_z17_3]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_z17_4]
  exact hPK_z17_5
private def cML_v17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 356, 371, 385, 398, 410, 421, 431, 440, 448, 455, 461, 466, 470, 473, 475]
private def rIL_v17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469]
private theorem hMF_v17 : cFastB 43 43 16 188 43 43 = 476 := by decide +kernel
private theorem hsB_v17 : Nat.sqrt 476 = 21 := by decide +kernel
private theorem hML_v17 : buildCMid 43 43 16 188 (nmin (145 + 1) 43) 0 = cML_v17 := by decide +kernel
private theorem hRL_v17 : buildRInf 14 476 200 1 = rIL_v17 := by decide +kernel
private theorem hTS_v17 : triStatsFast 145 43 43 16 = (59262, 4912320, 1604154) := by decide +kernel
private theorem hTR_v17_0 : triRankChunk 106 43 43 16 80 66 0 = 491184 := by decide +kernel
private theorem hTR_v17_1 : triRankChunk 106 43 43 16 66 0 491184 = 1841600 := by decide +kernel
private theorem hTR_v17 : triRankFastB 106 145 43 43 16 = 1841600 := by
  apply triRankFastB_of_chunk
  rw [show 145 + 1 = 80 + 66 by decide, triRankChunk_add, Nat.zero_add, hTR_v17_0]
  exact hTR_v17_1
private theorem hPK_v17_0 : pluckerChunk 145 43 43 16 188 14 21 cML_v17 rIL_v17 476 40 191 0 0 = (671088, 12134514) := by decide +kernel
private theorem hPK_v17_1 : pluckerChunk 145 43 43 16 188 14 21 cML_v17 rIL_v17 476 40 151 671088 12134514 = (2339780, 71017206) := by decide +kernel
private theorem hPK_v17_2 : pluckerChunk 145 43 43 16 188 14 21 cML_v17 rIL_v17 476 40 111 2339780 71017206 = (3260140, 139021646) := by decide +kernel
private theorem hPK_v17_3 : pluckerChunk 145 43 43 16 188 14 21 cML_v17 rIL_v17 476 40 71 3260140 139021646 = (3461264, 160750495) := by decide +kernel
private theorem hPK_v17_4 : pluckerChunk 145 43 43 16 188 14 21 cML_v17 rIL_v17 476 40 31 3461264 160750495 = (3461264, 160750495) := by decide +kernel
private theorem hPK_v17_5 : pluckerChunk 145 43 43 16 188 14 21 cML_v17 rIL_v17 476 31 0 3461264 160750495 = (3461264, 160750495) := by decide +kernel
private theorem hPK_v17 : pluckerUGFast 145 43 43 16 188 14 = (3461264, 160750495) := by
  apply pluckerUGFast_of_chunk hMF_v17 hsB_v17 hML_v17 hRL_v17
  rw [show 43 + 188 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_v17_0]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_v17_1]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_v17_2]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_v17_3]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_v17_4]
  exact hPK_v17_5

theorem entry17_2031 : proved 2031 2340 sheet17 := by
  change skewCheck 2031 2340 8500000 16 ⟨106, 145, 43, 43, 16, 14, 191⟩ = true
  exact skewCheck_of_vals hTS_v17 hTR_v17 hPK_z17 hPK_v17 (by decide +kernel)

def sheet45 : Device := ⟨⟨78, 107, 31, 31, 12, 21, 213⟩, 269, 2⟩

private def cML_z45 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_z45 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247]
private theorem hMF_z45 : cFastB 31 31 12 138 31 31 = 260 := by decide +kernel
private theorem hsB_z45 : Nat.sqrt 260 = 16 := by decide +kernel
private theorem hML_z45 : buildCMid 31 31 12 138 (nmin (107 + 1) 31) 0 = cML_z45 := by decide +kernel
private theorem hRL_z45 : buildRInf 2 260 200 1 = rIL_z45 := by decide +kernel
private theorem hPK_z45_0 : pluckerChunk 107 31 31 12 138 2 16 cML_z45 rIL_z45 260 40 129 0 0 = (455394, 3117974) := by decide +kernel
private theorem hPK_z45_1 : pluckerChunk 107 31 31 12 138 2 16 cML_z45 rIL_z45 260 40 89 455394 3117974 = (1103354, 21356871) := by decide +kernel
private theorem hPK_z45_2 : pluckerChunk 107 31 31 12 138 2 16 cML_z45 rIL_z45 260 40 49 1103354 21356871 = (1339477, 36521653) := by decide +kernel
private theorem hPK_z45_3 : pluckerChunk 107 31 31 12 138 2 16 cML_z45 rIL_z45 260 40 9 1339477 36521653 = (1344647, 37006936) := by decide +kernel
private theorem hPK_z45_4 : pluckerChunk 107 31 31 12 138 2 16 cML_z45 rIL_z45 260 9 0 1344647 37006936 = (1344647, 37006936) := by decide +kernel
private theorem hPK_z45 : pluckerUGFast 107 31 31 12 138 2 = (1344647, 37006936) := by
  apply pluckerUGFast_of_chunk hMF_z45 hsB_z45 hML_z45 hRL_z45
  rw [show 31 + 138 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_z45_0]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_z45_1]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_z45_2]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_z45_3]
  exact hPK_z45_4
private def cML_v45 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_v45 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243]
private theorem hMF_v45 : cFastB 31 31 12 138 31 31 = 260 := by decide +kernel
private theorem hsB_v45 : Nat.sqrt 260 = 16 := by decide +kernel
private theorem hML_v45 : buildCMid 31 31 12 138 (nmin (107 + 1) 31) 0 = cML_v45 := by decide +kernel
private theorem hRL_v45 : buildRInf 21 260 200 1 = rIL_v45 := by decide +kernel
private theorem hTS_v45 : triStatsFast 107 31 31 12 = (24050, 1466920, 471120) := by decide +kernel
private theorem hTR_v45_0 : triRankChunk 78 31 31 12 80 28 0 = 360488 := by decide +kernel
private theorem hTR_v45_1 : triRankChunk 78 31 31 12 28 0 360488 = 551563 := by decide +kernel
private theorem hTR_v45 : triRankFastB 78 107 31 31 12 = 551563 := by
  apply triRankFastB_of_chunk
  rw [show 107 + 1 = 80 + 28 by decide, triRankChunk_add, Nat.zero_add, hTR_v45_0]
  exact hTR_v45_1
private theorem hPK_v45_0 : pluckerChunk 107 31 31 12 138 21 16 cML_v45 rIL_v45 260 40 129 0 0 = (352847, 9375449) := by decide +kernel
private theorem hPK_v45_1 : pluckerChunk 107 31 31 12 138 21 16 cML_v45 rIL_v45 260 40 89 352847 9375449 = (752287, 29739609) := by decide +kernel
private theorem hPK_v45_2 : pluckerChunk 107 31 31 12 138 21 16 cML_v45 rIL_v45 260 40 49 752287 29739609 = (798832, 33566237) := by decide +kernel
private theorem hPK_v45_3 : pluckerChunk 107 31 31 12 138 21 16 cML_v45 rIL_v45 260 40 9 798832 33566237 = (798832, 33566237) := by decide +kernel
private theorem hPK_v45_4 : pluckerChunk 107 31 31 12 138 21 16 cML_v45 rIL_v45 260 9 0 798832 33566237 = (798832, 33566237) := by decide +kernel
private theorem hPK_v45 : pluckerUGFast 107 31 31 12 138 21 = (798832, 33566237) := by
  apply pluckerUGFast_of_chunk hMF_v45 hsB_v45 hML_v45 hRL_v45
  rw [show 31 + 138 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_v45_0]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_v45_1]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_v45_2]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_v45_3]
  exact hPK_v45_4

theorem entry45_2751 : proved 2751 2900 sheet45 := by
  change skewCheck 2751 2900 269 2 ⟨78, 107, 31, 31, 12, 21, 213⟩ = true
  exact skewCheck_of_vals hTS_v45 hTR_v45 hPK_z45 hPK_v45 (by decide +kernel)

def sheet73 : Device := ⟨⟨70, 96, 28, 28, 11, 19, 213⟩, 279, 1⟩

private def cML_z73 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_z73 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207]
private theorem hMF_z73 : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem hsB_z73 : Nat.sqrt 216 = 14 := by decide +kernel
private theorem hML_z73 : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_z73 := by decide +kernel
private theorem hRL_z73 : buildRInf 1 216 200 1 = rIL_z73 := by decide +kernel
private theorem hPK_z73_0 : pluckerChunk 96 28 28 11 124 1 14 cML_z73 rIL_z73 216 40 112 0 0 = (370114, 2294450) := by decide +kernel
private theorem hPK_z73_1 : pluckerChunk 96 28 28 11 124 1 14 cML_z73 rIL_z73 216 40 72 370114 2294450 = (818461, 15096251) := by decide +kernel
private theorem hPK_z73_2 : pluckerChunk 96 28 28 11 124 1 14 cML_z73 rIL_z73 216 40 32 818461 15096251 = (933825, 22291984) := by decide +kernel
private theorem hPK_z73_3 : pluckerChunk 96 28 28 11 124 1 14 cML_z73 rIL_z73 216 32 0 933825 22291984 = (933834, 22292835) := by decide +kernel
private theorem hPK_z73 : pluckerUGFast 96 28 28 11 124 1 = (933834, 22292835) := by
  apply pluckerUGFast_of_chunk hMF_z73 hsB_z73 hML_z73 hRL_z73
  rw [show 28 + 124 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_z73_0]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_z73_1]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_z73_2]
  exact hPK_z73_3
private def cML_v73 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_v73 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192]
private theorem hMF_v73 : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem hsB_v73 : Nat.sqrt 216 = 14 := by decide +kernel
private theorem hML_v73 : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_v73 := by decide +kernel
private theorem hRL_v73 : buildRInf 19 216 200 1 = rIL_v73 := by decide +kernel
private theorem hTS_v73 : triStatsFast 96 28 28 11 = (17928, 981846, 317470) := by decide +kernel
private theorem hTR_v73_0 : triRankChunk 70 28 28 11 80 17 0 = 314860 := by decide +kernel
private theorem hTR_v73_1 : triRankChunk 70 28 28 11 17 0 314860 = 369137 := by decide +kernel
private theorem hTR_v73 : triRankFastB 70 96 28 28 11 = 369137 := by
  apply triRankFastB_of_chunk
  rw [show 96 + 1 = 80 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_v73_0]
  exact hTR_v73_1
private theorem hPK_v73_0 : pluckerChunk 96 28 28 11 124 19 14 cML_v73 rIL_v73 216 40 112 0 0 = (278553, 7077841) := by decide +kernel
private theorem hPK_v73_1 : pluckerChunk 96 28 28 11 124 19 14 cML_v73 rIL_v73 216 40 72 278553 7077841 = (523038, 19398490) := by decide +kernel
private theorem hPK_v73_2 : pluckerChunk 96 28 28 11 124 19 14 cML_v73 rIL_v73 216 40 32 523038 19398490 = (532173, 20133206) := by decide +kernel
private theorem hPK_v73_3 : pluckerChunk 96 28 28 11 124 19 14 cML_v73 rIL_v73 216 32 0 532173 20133206 = (532173, 20133206) := by decide +kernel
private theorem hPK_v73 : pluckerUGFast 96 28 28 11 124 19 = (532173, 20133206) := by
  apply pluckerUGFast_of_chunk hMF_v73 hsB_v73 hML_v73 hRL_v73
  rw [show 28 + 124 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_v73_0]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_v73_1]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_v73_2]
  exact hPK_v73_3

theorem entry73_2601 : proved 2601 2750 sheet73 := by
  change skewCheck 2601 2750 279 1 ⟨70, 96, 28, 28, 11, 19, 213⟩ = true
  exact skewCheck_of_vals hTS_v73 hTR_v73 hPK_z73 hPK_v73 (by decide +kernel)

def sheet101 : Device := ⟨⟨61, 84, 24, 24, 8, 3, 143⟩, 8500000, 8⟩

private def cML_z101 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 125, 132, 138, 143, 147, 150, 152]
private def rIL_z101 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148]
private theorem hMF_z101 : cFastB 24 24 8 108 24 24 = 153 := by decide +kernel
private theorem hsB_z101 : Nat.sqrt 153 = 12 := by decide +kernel
private theorem hML_z101 : buildCMid 24 24 8 108 (nmin (84 + 1) 24) 0 = cML_z101 := by decide +kernel
private theorem hRL_z101 : buildRInf 8 153 200 1 = rIL_z101 := by decide +kernel
private theorem hPK_z101_0 : pluckerChunk 84 24 24 8 108 8 12 cML_z101 rIL_z101 153 40 92 0 0 = (219878, 3458915) := by decide +kernel
private theorem hPK_z101_1 : pluckerChunk 84 24 24 8 108 8 12 cML_z101 rIL_z101 153 40 52 219878 3458915 = (377634, 10145978) := by decide +kernel
private theorem hPK_z101_2 : pluckerChunk 84 24 24 8 108 8 12 cML_z101 rIL_z101 153 40 12 377634 10145978 = (381174, 10401206) := by decide +kernel
private theorem hPK_z101_3 : pluckerChunk 84 24 24 8 108 8 12 cML_z101 rIL_z101 153 12 0 381174 10401206 = (381174, 10401206) := by decide +kernel
private theorem hPK_z101 : pluckerUGFast 84 24 24 8 108 8 = (381174, 10401206) := by
  apply pluckerUGFast_of_chunk hMF_z101 hsB_z101 hML_z101 hRL_z101
  rw [show 24 + 108 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_z101_0]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_z101_1]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_z101_2]
  exact hPK_z101_3
private def cML_v101 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 125, 132, 138, 143, 147, 150, 152]
private def rIL_v101 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151]
private theorem hMF_v101 : cFastB 24 24 8 108 24 24 = 153 := by decide +kernel
private theorem hsB_v101 : Nat.sqrt 153 = 12 := by decide +kernel
private theorem hML_v101 : buildCMid 24 24 8 108 (nmin (84 + 1) 24) 0 = cML_v101 := by decide +kernel
private theorem hRL_v101 : buildRInf 3 153 200 1 = rIL_v101 := by decide +kernel
private theorem hTS_v101 : triStatsFast 84 24 24 8 = (11169, 533766, 165252) := by decide +kernel
private theorem hTR_v101_0 : triRankChunk 61 24 24 8 80 5 0 = 198625 := by decide +kernel
private theorem hTR_v101_1 : triRankChunk 61 24 24 8 5 0 198625 = 200655 := by decide +kernel
private theorem hTR_v101 : triRankFastB 61 84 24 24 8 = 200655 := by
  apply triRankFastB_of_chunk
  rw [show 84 + 1 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_v101_0]
  exact hTR_v101_1
private theorem hPK_v101_0 : pluckerChunk 84 24 24 8 108 3 12 cML_v101 rIL_v101 153 40 92 0 0 = (242259, 2421272) := by decide +kernel
private theorem hPK_v101_1 : pluckerChunk 84 24 24 8 108 3 12 cML_v101 rIL_v101 153 40 52 242259 2421272 = (443119, 9695832) := by decide +kernel
private theorem hPK_v101_2 : pluckerChunk 84 24 24 8 108 3 12 cML_v101 rIL_v101 153 40 12 443119 9695832 = (457514, 10645373) := by decide +kernel
private theorem hPK_v101_3 : pluckerChunk 84 24 24 8 108 3 12 cML_v101 rIL_v101 153 12 0 457514 10645373 = (457514, 10645373) := by decide +kernel
private theorem hPK_v101 : pluckerUGFast 84 24 24 8 108 3 = (457514, 10645373) := by
  apply pluckerUGFast_of_chunk hMF_v101 hsB_v101 hML_v101 hRL_v101
  rw [show 24 + 108 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_v101_0]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_v101_1]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_v101_2]
  exact hPK_v101_3

theorem entry101_2601 : proved 2601 2750 sheet101 := by
  change skewCheck 2601 2750 8500000 8 ⟨61, 84, 24, 24, 8, 3, 143⟩ = true
  exact skewCheck_of_vals hTS_v101 hTR_v101 hPK_z101 hPK_v101 (by decide +kernel)

def sheet129 : Device := ⟨⟨54, 74, 22, 22, 9, 7, 55⟩, 319, 0⟩

private def cML_z129 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_z129 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132]
private theorem hMF_z129 : cFastB 22 22 9 96 22 22 = 140 := by decide +kernel
private theorem hsB_z129 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem hML_z129 : buildCMid 22 22 9 96 (nmin (74 + 1) 22) 0 = cML_z129 := by decide +kernel
private theorem hRL_z129 : buildRInf 0 140 200 1 = rIL_z129 := by decide +kernel
private theorem hPK_z129_0 : pluckerChunk 74 22 22 9 96 0 11 cML_z129 rIL_z129 140 40 78 0 0 = (210052, 1307420) := by decide +kernel
private theorem hPK_z129_1 : pluckerChunk 74 22 22 9 96 0 11 cML_z129 rIL_z129 140 40 38 210052 1307420 = (371367, 6222253) := by decide +kernel
private theorem hPK_z129_2 : pluckerChunk 74 22 22 9 96 0 11 cML_z129 rIL_z129 140 38 0 371367 6222253 = (378899, 6668706) := by decide +kernel
private theorem hPK_z129 : pluckerUGFast 74 22 22 9 96 0 = (378899, 6668706) := by
  apply pluckerUGFast_of_chunk hMF_z129 hsB_z129 hML_z129 hRL_z129
  rw [show 22 + 96 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_z129_0]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_z129_1]
  exact hPK_z129_2
private def cML_v129 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_v129 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem hMF_v129 : cFastB 22 22 9 96 22 22 = 140 := by decide +kernel
private theorem hsB_v129 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem hML_v129 : buildCMid 22 22 9 96 (nmin (74 + 1) 22) 0 = cML_v129 := by decide +kernel
private theorem hRL_v129 : buildRInf 7 140 200 1 = rIL_v129 := by decide +kernel
private theorem hTS_v129 : triStatsFast 74 22 22 9 = (8960, 379085, 124890) := by decide +kernel
private theorem hTR_v129_0 : triRankChunk 54 22 22 9 75 0 0 = 142499 := by decide +kernel
private theorem hTR_v129 : triRankFastB 54 74 22 22 9 = 142499 := by
  apply triRankFastB_of_chunk
  exact hTR_v129_0
private theorem hPK_v129_0 : pluckerChunk 74 22 22 9 96 7 11 cML_v129 rIL_v129 140 40 78 0 0 = (176454, 2667065) := by decide +kernel
private theorem hPK_v129_1 : pluckerChunk 74 22 22 9 96 7 11 cML_v129 rIL_v129 140 40 38 176454 2667065 = (270324, 6444022) := by decide +kernel
private theorem hPK_v129_2 : pluckerChunk 74 22 22 9 96 7 11 cML_v129 rIL_v129 140 38 0 270324 6444022 = (270338, 6445031) := by decide +kernel
private theorem hPK_v129 : pluckerUGFast 74 22 22 9 96 7 = (270338, 6445031) := by
  apply pluckerUGFast_of_chunk hMF_v129 hsB_v129 hML_v129 hRL_v129
  rw [show 22 + 96 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_v129_0]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_v129_1]
  exact hPK_v129_2

theorem entry129_3201 : proved 3201 3429 sheet129 := by
  change skewCheck 3201 3429 319 0 ⟨54, 74, 22, 22, 9, 7, 55⟩ = true
  exact skewCheck_of_vals hTS_v129 hTR_v129 hPK_z129 hPK_v129 (by decide +kernel)

def sheet157 : Device := ⟨⟨44, 60, 18, 18, 7, 1, 98⟩, 319, 0⟩

private def cML_z157 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_z157 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem hMF_z157 : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem hsB_z157 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem hML_z157 : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_z157 := by decide +kernel
private theorem hRL_z157 : buildRInf 0 96 200 1 = rIL_z157 := by decide +kernel
private theorem hPK_z157_0 : pluckerChunk 60 18 18 7 78 0 9 cML_z157 rIL_z157 96 40 56 0 0 = (120799, 904018) := by decide +kernel
private theorem hPK_z157_1 : pluckerChunk 60 18 18 7 78 0 9 cML_z157 rIL_z157 96 40 16 120799 904018 = (171250, 2463168) := by decide +kernel
private theorem hPK_z157_2 : pluckerChunk 60 18 18 7 78 0 9 cML_z157 rIL_z157 96 16 0 171250 2463168 = (171250, 2463168) := by decide +kernel
private theorem hPK_z157 : pluckerUGFast 60 18 18 7 78 0 = (171250, 2463168) := by
  apply pluckerUGFast_of_chunk hMF_z157 hsB_z157 hML_z157 hRL_z157
  rw [show 18 + 78 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_z157_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_z157_1]
  exact hPK_z157_2
private def cML_v157 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_v157 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem hMF_v157 : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem hsB_v157 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem hML_v157 : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_v157 := by decide +kernel
private theorem hRL_v157 : buildRInf 1 96 200 1 = rIL_v157 := by decide +kernel
private theorem hTS_v157 : triStatsFast 60 18 18 7 = (4992, 171400, 56384) := by decide +kernel
private theorem hTR_v157_0 : triRankChunk 44 18 18 7 61 0 0 = 65271 := by decide +kernel
private theorem hTR_v157 : triRankFastB 44 60 18 18 7 = 65271 := by
  apply triRankFastB_of_chunk
  exact hTR_v157_0
private theorem hPK_v157_0 : pluckerChunk 60 18 18 7 78 1 9 cML_v157 rIL_v157 96 40 56 0 0 = (115960, 1051757) := by decide +kernel
private theorem hPK_v157_1 : pluckerChunk 60 18 18 7 78 1 9 cML_v157 rIL_v157 96 40 16 115960 1051757 = (158976, 2454306) := by decide +kernel
private theorem hPK_v157_2 : pluckerChunk 60 18 18 7 78 1 9 cML_v157 rIL_v157 96 16 0 158976 2454306 = (158976, 2454306) := by decide +kernel
private theorem hPK_v157 : pluckerUGFast 60 18 18 7 78 1 = (158976, 2454306) := by
  apply pluckerUGFast_of_chunk hMF_v157 hsB_v157 hML_v157 hRL_v157
  rw [show 18 + 78 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_v157_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_v157_1]
  exact hPK_v157_2

theorem entry157_2031 : proved 2031 2340 sheet157 := by
  change skewCheck 2031 2340 319 0 ⟨44, 60, 18, 18, 7, 1, 98⟩ = true
  exact skewCheck_of_vals hTS_v157 hTR_v157 hPK_z157 hPK_v157 (by decide +kernel)

def sheet185 : Device := ⟨⟨37, 51, 14, 14, 5, 1, 76⟩, 319, 0⟩

private def cML_z185 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_z185 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem hMF_z185 : cFastB 14 14 5 65 14 14 = 60 := by decide +kernel
private theorem hsB_z185 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem hML_z185 : buildCMid 14 14 5 65 (nmin (51 + 1) 14) 0 = cML_z185 := by decide +kernel
private theorem hRL_z185 : buildRInf 0 60 200 1 = rIL_z185 := by decide +kernel
private theorem hPK_z185_0 : pluckerChunk 51 14 14 5 65 0 7 cML_z185 rIL_z185 60 40 39 0 0 = (65000, 578157) := by decide +kernel
private theorem hPK_z185_1 : pluckerChunk 51 14 14 5 65 0 7 cML_z185 rIL_z185 60 39 0 65000 578157 = (77836, 985527) := by decide +kernel
private theorem hPK_z185 : pluckerUGFast 51 14 14 5 65 0 = (77836, 985527) := by
  apply pluckerUGFast_of_chunk hMF_z185 hsB_z185 hML_z185 hRL_z185
  rw [show 14 + 65 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_z185_0]
  exact hPK_z185_1
private def cML_v185 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_v185 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem hMF_v185 : cFastB 14 14 5 65 14 14 = 60 := by decide +kernel
private theorem hsB_v185 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem hML_v185 : buildCMid 14 14 5 65 (nmin (51 + 1) 14) 0 = cML_v185 := by decide +kernel
private theorem hRL_v185 : buildRInf 1 60 200 1 = rIL_v185 := by decide +kernel
private theorem hTS_v185 : triStatsFast 51 14 14 5 = (2700, 77965, 23405) := by decide +kernel
private theorem hTR_v185_0 : triRankChunk 37 14 14 5 52 0 0 = 29820 := by decide +kernel
private theorem hTR_v185 : triRankFastB 37 51 14 14 5 = 29820 := by
  apply triRankFastB_of_chunk
  exact hTR_v185_0
private theorem hPK_v185_0 : pluckerChunk 51 14 14 5 65 1 7 cML_v185 rIL_v185 60 40 39 0 0 = (61466, 644787) := by decide +kernel
private theorem hPK_v185_1 : pluckerChunk 51 14 14 5 65 1 7 cML_v185 rIL_v185 60 39 0 61466 644787 = (71529, 980649) := by decide +kernel
private theorem hPK_v185 : pluckerUGFast 51 14 14 5 65 1 = (71529, 980649) := by
  apply pluckerUGFast_of_chunk hMF_v185 hsB_v185 hML_v185 hRL_v185
  rw [show 14 + 65 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_v185_0]
  exact hPK_v185_1

theorem entry185_2751 : proved 2751 2900 sheet185 := by
  change skewCheck 2751 2900 319 0 ⟨37, 51, 14, 14, 5, 1, 76⟩ = true
  exact skewCheck_of_vals hTS_v185 hTR_v185 hPK_z185 hPK_v185 (by decide +kernel)

def sheet213 : Device := ⟨⟨32, 44, 12, 12, 4, 0, 99⟩, 319, 0⟩

private def cML_z213 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_z213 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_z213 : cFastB 12 12 4 56 12 12 = 45 := by decide +kernel
private theorem hsB_z213 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem hML_z213 : buildCMid 12 12 4 56 (nmin (44 + 1) 12) 0 = cML_z213 := by decide +kernel
private theorem hRL_z213 : buildRInf 0 45 200 1 = rIL_z213 := by decide +kernel
private theorem hPK_z213_0 : pluckerChunk 44 12 12 4 56 0 6 cML_z213 rIL_z213 45 40 28 0 0 = (40116, 373314) := by decide +kernel
private theorem hPK_z213_1 : pluckerChunk 44 12 12 4 56 0 6 cML_z213 rIL_z213 45 28 0 40116 373314 = (43569, 481753) := by decide +kernel
private theorem hPK_z213 : pluckerUGFast 44 12 12 4 56 0 = (43569, 481753) := by
  apply pluckerUGFast_of_chunk hMF_z213 hsB_z213 hML_z213 hRL_z213
  rw [show 12 + 56 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_z213_0]
  exact hPK_z213_1
private def cML_v213 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_v213 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_v213 : cFastB 12 12 4 56 12 12 = 45 := by decide +kernel
private theorem hsB_v213 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem hML_v213 : buildCMid 12 12 4 56 (nmin (44 + 1) 12) 0 = cML_v213 := by decide +kernel
private theorem hRL_v213 : buildRInf 0 45 200 1 = rIL_v213 := by decide +kernel
private theorem hTS_v213 : triStatsFast 44 12 12 4 = (1755, 43680, 12870) := by decide +kernel
private theorem hTR_v213_0 : triRankChunk 32 12 12 4 45 0 0 = 16900 := by decide +kernel
private theorem hTR_v213 : triRankFastB 32 44 12 12 4 = 16900 := by
  apply triRankFastB_of_chunk
  exact hTR_v213_0
private theorem hPK_v213_0 : pluckerChunk 44 12 12 4 56 0 6 cML_v213 rIL_v213 45 40 28 0 0 = (40116, 373314) := by decide +kernel
private theorem hPK_v213_1 : pluckerChunk 44 12 12 4 56 0 6 cML_v213 rIL_v213 45 28 0 40116 373314 = (43569, 481753) := by decide +kernel
private theorem hPK_v213 : pluckerUGFast 44 12 12 4 56 0 = (43569, 481753) := by
  apply pluckerUGFast_of_chunk hMF_v213 hsB_v213 hML_v213 hRL_v213
  rw [show 12 + 56 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_v213_0]
  exact hPK_v213_1

theorem entry213_2751 : proved 2751 2900 sheet213 := by
  change skewCheck 2751 2900 319 0 ⟨32, 44, 12, 12, 4, 0, 99⟩ = true
  exact skewCheck_of_vals hTS_v213 hTR_v213 hPK_z213 hPK_v213 (by decide +kernel)


end Koala7039.Projection.Cases
