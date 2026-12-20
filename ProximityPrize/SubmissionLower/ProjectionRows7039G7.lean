import ProximityPrize.SubmissionLower.ProjectionRule7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 24000
namespace Koala7039.Projection
open Koala7000.MiddleBanks
def device7 : Device := ⟨⟨96, 132, 36, 36, 15, 21, 314⟩, 25000000, 15⟩

private def cML_z7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349, 351]
private def rIL_z7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342]
private theorem hMF_z7 : cFastB 36 36 15 168 36 36 = 352 := by decide +kernel
private theorem hsB_z7 : Nat.sqrt 352 = 18 := by decide +kernel
private theorem hML_z7 : buildCMid 36 36 15 168 (nmin (132 + 1) 36) 0 = cML_z7 := by decide +kernel
private theorem hRL_z7 : buildRInf 15 352 200 1 = rIL_z7 := by decide +kernel
private theorem hPK_z7_0 : pluckerChunk 132 36 36 15 168 15 18 cML_z7 rIL_z7 352 40 164 0 0 = (574921, 11143967) := by decide +kernel
private theorem hPK_z7_1 : pluckerChunk 132 36 36 15 168 15 18 cML_z7 rIL_z7 352 40 124 574921 11143967 = (1582560, 53271441) := by decide +kernel
private theorem hPK_z7_2 : pluckerChunk 132 36 36 15 168 15 18 cML_z7 rIL_z7 352 40 84 1582560 53271441 = (2027005, 88714390) := by decide +kernel
private theorem hPK_z7_3 : pluckerChunk 132 36 36 15 168 15 18 cML_z7 rIL_z7 352 40 44 2027005 88714390 = (2055384, 91857180) := by decide +kernel
private theorem hPK_z7_4 : pluckerChunk 132 36 36 15 168 15 18 cML_z7 rIL_z7 352 40 4 2055384 91857180 = (2055384, 91857180) := by decide +kernel
private theorem hPK_z7_5 : pluckerChunk 132 36 36 15 168 15 18 cML_z7 rIL_z7 352 4 0 2055384 91857180 = (2055384, 91857180) := by decide +kernel
private theorem hPK_z7 : pluckerUGFast 132 36 36 15 168 15 = (2055384, 91857180) := by
  apply pluckerUGFast_of_chunk hMF_z7 hsB_z7 hML_z7 hRL_z7
  rw [show 36 + 168 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_0]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_1]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_2]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_3]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_4]
  exact hPK_z7_5
private def cML_v7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349, 351]
private def rIL_v7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331]
private theorem hMF_v7 : cFastB 36 36 15 168 36 36 = 352 := by decide +kernel
private theorem hsB_v7 : Nat.sqrt 352 = 18 := by decide +kernel
private theorem hML_v7 : buildCMid 36 36 15 168 (nmin (132 + 1) 36) 0 = cML_v7 := by decide +kernel
private theorem hRL_v7 : buildRInf 21 352 200 1 = rIL_v7 := by decide +kernel
private theorem hTS_v7 : triStatsFast 132 36 36 15 = (40480, 3025176, 932392) := by decide +kernel
private theorem hTR_v7_0 : triRankChunk 96 36 36 15 80 53 0 = 385808 := by decide +kernel
private theorem hTR_v7_1 : triRankChunk 96 36 36 15 53 0 385808 = 1148152 := by decide +kernel
private theorem hTR_v7 : triRankFastB 96 132 36 36 15 = 1148152 := by
  apply triRankFastB_of_chunk
  rw [show 132 + 1 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_v7_0]
  exact hTR_v7_1
private theorem hPK_v7_0 : pluckerChunk 132 36 36 15 168 21 18 cML_v7 rIL_v7 352 40 164 0 0 = (540118, 13720338) := by decide +kernel
private theorem hPK_v7_1 : pluckerChunk 132 36 36 15 168 21 18 cML_v7 rIL_v7 352 40 124 540118 13720338 = (1461478, 57756858) := by decide +kernel
private theorem hPK_v7_2 : pluckerChunk 132 36 36 15 168 21 18 cML_v7 rIL_v7 352 40 84 1461478 57756858 = (1820048, 88246910) := by decide +kernel
private theorem hPK_v7_3 : pluckerChunk 132 36 36 15 168 21 18 cML_v7 rIL_v7 352 40 44 1820048 88246910 = (1829417, 89336347) := by decide +kernel
private theorem hPK_v7_4 : pluckerChunk 132 36 36 15 168 21 18 cML_v7 rIL_v7 352 40 4 1829417 89336347 = (1829417, 89336347) := by decide +kernel
private theorem hPK_v7_5 : pluckerChunk 132 36 36 15 168 21 18 cML_v7 rIL_v7 352 4 0 1829417 89336347 = (1829417, 89336347) := by decide +kernel
private theorem hPK_v7 : pluckerUGFast 132 36 36 15 168 21 = (1829417, 89336347) := by
  apply pluckerUGFast_of_chunk hMF_v7 hsB_v7 hML_v7 hRL_v7
  rw [show 36 + 168 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_0]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_1]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_2]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_3]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_4]
  exact hPK_v7_5

theorem checked7_3201 : proved 3201 3429 device7 := by
  change skewCheck 3201 3429 25000000 15 ⟨96, 132, 36, 36, 15, 21, 314⟩ = true
  exact skewCheck_of_vals hTS_v7 hTR_v7 hPK_z7 hPK_v7 (by decide +kernel)

def device16 : Device := ⟨⟨80, 110, 31, 31, 11, 10, 164⟩, 8500000, 11⟩

private def cML_z16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_z16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem hMF_z16 : cFastB 31 31 11 141 31 31 = 252 := by decide +kernel
private theorem hsB_z16 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_z16 : buildCMid 31 31 11 141 (nmin (110 + 1) 31) 0 = cML_z16 := by decide +kernel
private theorem hRL_z16 : buildRInf 11 252 200 1 = rIL_z16 := by decide +kernel
private theorem hPK_z16_0 : pluckerChunk 110 31 31 11 141 11 15 cML_z16 rIL_z16 252 40 132 0 0 = (412127, 6843148) := by decide +kernel
private theorem hPK_z16_1 : pluckerChunk 110 31 31 11 141 11 15 cML_z16 rIL_z16 252 40 92 412127 6843148 = (930967, 28479708) := by decide +kernel
private theorem hPK_z16_2 : pluckerChunk 110 31 31 11 141 11 15 cML_z16 rIL_z16 252 40 52 930967 28479708 = (1058420, 38136842) := by decide +kernel
private theorem hPK_z16_3 : pluckerChunk 110 31 31 11 141 11 15 cML_z16 rIL_z16 252 40 12 1058420 38136842 = (1058420, 38136842) := by decide +kernel
private theorem hPK_z16_4 : pluckerChunk 110 31 31 11 141 11 15 cML_z16 rIL_z16 252 12 0 1058420 38136842 = (1058420, 38136842) := by decide +kernel
private theorem hPK_z16 : pluckerUGFast 110 31 31 11 141 11 = (1058420, 38136842) := by
  apply pluckerUGFast_of_chunk hMF_z16 hsB_z16 hML_z16 hRL_z16
  rw [show 31 + 141 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_z16_0]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_z16_1]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_z16_2]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_z16_3]
  exact hPK_z16_4
private def cML_v16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_v16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235]
private theorem hMF_v16 : cFastB 31 31 11 141 31 31 = 252 := by decide +kernel
private theorem hsB_v16 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_v16 : buildCMid 31 31 11 141 (nmin (110 + 1) 31) 0 = cML_v16 := by decide +kernel
private theorem hRL_v16 : buildRInf 10 252 200 1 = rIL_v16 := by decide +kernel
private theorem hTS_v16 : triStatsFast 110 31 31 11 = (24066, 1504020, 465830) := by decide +kernel
private theorem hTR_v16_0 : triRankChunk 80 31 31 11 80 31 0 = 337476 := by decide +kernel
private theorem hTR_v16_1 : triRankChunk 80 31 31 11 31 0 337476 = 567216 := by decide +kernel
private theorem hTR_v16 : triRankFastB 80 110 31 31 11 = 567216 := by
  apply triRankFastB_of_chunk
  rw [show 110 + 1 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_v16_0]
  exact hTR_v16_1
private theorem hPK_v16_0 : pluckerChunk 110 31 31 11 141 10 15 cML_v16 rIL_v16 252 40 132 0 0 = (417405, 6498456) := by decide +kernel
private theorem hPK_v16_1 : pluckerChunk 110 31 31 11 141 10 15 cML_v16 rIL_v16 252 40 92 417405 6498456 = (947765, 28030216) := by decide +kernel
private theorem hPK_v16_2 : pluckerChunk 110 31 31 11 141 10 15 cML_v16 rIL_v16 252 40 52 947765 28030216 = (1084595, 38286549) := by decide +kernel
private theorem hPK_v16_3 : pluckerChunk 110 31 31 11 141 10 15 cML_v16 rIL_v16 252 40 12 1084595 38286549 = (1084595, 38286549) := by decide +kernel
private theorem hPK_v16_4 : pluckerChunk 110 31 31 11 141 10 15 cML_v16 rIL_v16 252 12 0 1084595 38286549 = (1084595, 38286549) := by decide +kernel
private theorem hPK_v16 : pluckerUGFast 110 31 31 11 141 10 = (1084595, 38286549) := by
  apply pluckerUGFast_of_chunk hMF_v16 hsB_v16 hML_v16 hRL_v16
  rw [show 31 + 141 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_v16_0]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_v16_1]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_v16_2]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_v16_3]
  exact hPK_v16_4

theorem checked16_2901 : proved 2901 3200 device16 := by
  change skewCheck 2901 3200 8500000 11 ⟨80, 110, 31, 31, 11, 10, 164⟩ = true
  exact skewCheck_of_vals hTS_v16 hTR_v16 hPK_z16 hPK_v16 (by decide +kernel)

def device25 : Device := ⟨⟨66, 90, 26, 26, 10, 2, 160⟩, 8500000, 10⟩

private def cML_z25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_z25 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177]
private theorem hMF_z25 : cFastB 26 26 10 116 26 26 = 187 := by decide +kernel
private theorem hsB_z25 : Nat.sqrt 187 = 13 := by decide +kernel
private theorem hML_z25 : buildCMid 26 26 10 116 (nmin (90 + 1) 26) 0 = cML_z25 := by decide +kernel
private theorem hRL_z25 : buildRInf 10 187 200 1 = rIL_z25 := by decide +kernel
private theorem hPK_z25_0 : pluckerChunk 90 26 26 10 116 10 13 cML_z25 rIL_z25 187 40 102 0 0 = (269097, 4576555) := by decide +kernel
private theorem hPK_z25_1 : pluckerChunk 90 26 26 10 116 10 13 cML_z25 rIL_z25 187 40 62 269097 4576555 = (498557, 14507934) := by decide +kernel
private theorem hPK_z25_2 : pluckerChunk 90 26 26 10 116 10 13 cML_z25 rIL_z25 187 40 22 498557 14507934 = (510626, 15390362) := by decide +kernel
private theorem hPK_z25_3 : pluckerChunk 90 26 26 10 116 10 13 cML_z25 rIL_z25 187 22 0 510626 15390362 = (510626, 15390362) := by decide +kernel
private theorem hPK_z25 : pluckerUGFast 90 26 26 10 116 10 = (510626, 15390362) := by
  apply pluckerUGFast_of_chunk hMF_z25 hsB_z25 hML_z25 hRL_z25
  rw [show 26 + 116 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_z25_0]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_z25_1]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_z25_2]
  exact hPK_z25_3
private def cML_v25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_v25 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem hMF_v25 : cFastB 26 26 10 116 26 26 = 187 := by decide +kernel
private theorem hsB_v25 : Nat.sqrt 187 = 13 := by decide +kernel
private theorem hML_v25 : buildCMid 26 26 10 116 (nmin (90 + 1) 26) 0 = cML_v25 := by decide +kernel
private theorem hRL_v25 : buildRInf 2 187 200 1 = rIL_v25 := by decide +kernel
private theorem hTS_v25 : triStatsFast 90 26 26 10 = (14586, 748000, 239030) := by decide +kernel
private theorem hTR_v25_0 : triRankChunk 66 26 26 10 80 11 0 = 269290 := by decide +kernel
private theorem hTR_v25_1 : triRankChunk 66 26 26 10 11 0 269290 = 286021 := by decide +kernel
private theorem hTR_v25 : triRankFastB 66 90 26 26 10 = 286021 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_v25_0]
  exact hTR_v25_1
private theorem hPK_v25_0 : pluckerChunk 90 26 26 10 116 2 13 cML_v25 rIL_v25 187 40 102 0 0 = (309248, 2454043) := by decide +kernel
private theorem hPK_v25_1 : pluckerChunk 90 26 26 10 116 2 13 cML_v25 rIL_v25 187 40 62 309248 2454043 = (626162, 12749355) := by decide +kernel
private theorem hPK_v25_2 : pluckerChunk 90 26 26 10 116 2 13 cML_v25 rIL_v25 187 40 22 626162 12749355 = (676203, 15952565) := by decide +kernel
private theorem hPK_v25_3 : pluckerChunk 90 26 26 10 116 2 13 cML_v25 rIL_v25 187 22 0 676203 15952565 = (676203, 15952565) := by decide +kernel
private theorem hPK_v25 : pluckerUGFast 90 26 26 10 116 2 = (676203, 15952565) := by
  apply pluckerUGFast_of_chunk hMF_v25 hsB_v25 hML_v25 hRL_v25
  rw [show 26 + 116 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_v25_0]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_v25_1]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_v25_2]
  exact hPK_v25_3

theorem checked25_2031 : proved 2031 2340 device25 := by
  change skewCheck 2031 2340 8500000 10 ⟨66, 90, 26, 26, 10, 2, 160⟩ = true
  exact skewCheck_of_vals hTS_v25 hTR_v25 hPK_z25 hPK_v25 (by decide +kernel)

def device34 : Device := ⟨⟨51, 70, 20, 20, 8, 3, 112⟩, 199, 1⟩

private def cML_z34 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_z34 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem hMF_z34 : cFastB 20 20 8 90 20 20 = 117 := by decide +kernel
private theorem hsB_z34 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem hML_z34 : buildCMid 20 20 8 90 (nmin (70 + 1) 20) 0 = cML_z34 := by decide +kernel
private theorem hRL_z34 : buildRInf 1 117 200 1 = rIL_z34 := by decide +kernel
private theorem hPK_z34_0 : pluckerChunk 70 20 20 8 90 1 10 cML_z34 rIL_z34 117 40 70 0 0 = (166835, 1402809) := by decide +kernel
private theorem hPK_z34_1 : pluckerChunk 70 20 20 8 90 1 10 cML_z34 rIL_z34 117 40 30 166835 1402809 = (265400, 4732197) := by decide +kernel
private theorem hPK_z34_2 : pluckerChunk 70 20 20 8 90 1 10 cML_z34 rIL_z34 117 30 0 265400 4732197 = (266216, 4783122) := by decide +kernel
private theorem hPK_z34 : pluckerUGFast 70 20 20 8 90 1 = (266216, 4783122) := by
  apply pluckerUGFast_of_chunk hMF_z34 hsB_z34 hML_z34 hRL_z34
  rw [show 20 + 90 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_z34_0]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_z34_1]
  exact hPK_z34_2
private def cML_v34 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_v34 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114]
private theorem hMF_v34 : cFastB 20 20 8 90 20 20 = 117 := by decide +kernel
private theorem hsB_v34 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem hML_v34 : buildCMid 20 20 8 90 (nmin (70 + 1) 20) 0 = cML_v34 := by decide +kernel
private theorem hRL_v34 : buildRInf 3 117 200 1 = rIL_v34 := by decide +kernel
private theorem hTS_v34 : triStatsFast 70 20 20 8 = (7137, 284271, 90180) := by decide +kernel
private theorem hTR_v34_0 : triRankChunk 51 20 20 8 71 0 0 = 107802 := by decide +kernel
private theorem hTR_v34 : triRankFastB 51 70 20 20 8 = 107802 := by
  apply triRankFastB_of_chunk
  exact hTR_v34_0
private theorem hPK_v34_0 : pluckerChunk 70 20 20 8 90 3 10 cML_v34 rIL_v34 117 40 70 0 0 = (157399, 1761566) := by decide +kernel
private theorem hPK_v34_1 : pluckerChunk 70 20 20 8 90 3 10 cML_v34 rIL_v34 117 40 30 157399 1761566 = (238434, 4735412) := by decide +kernel
private theorem hPK_v34_2 : pluckerChunk 70 20 20 8 90 3 10 cML_v34 rIL_v34 117 30 0 238434 4735412 = (238496, 4739551) := by decide +kernel
private theorem hPK_v34 : pluckerUGFast 70 20 20 8 90 3 = (238496, 4739551) := by
  apply pluckerUGFast_of_chunk hMF_v34 hsB_v34 hML_v34 hRL_v34
  rw [show 20 + 90 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_v34_0]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_v34_1]
  exact hPK_v34_2

theorem checked34_2341 : proved 2341 2600 device34 := by
  change skewCheck 2341 2600 199 1 ⟨51, 70, 20, 20, 8, 3, 112⟩ = true
  exact skewCheck_of_vals hTS_v34 hTR_v34 hPK_z34 hPK_v34 (by decide +kernel)

def device43 : Device := ⟨⟨41, 56, 17, 17, 7, 4, 63⟩, 229, 0⟩

private def cML_z43 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_z43 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem hMF_z43 : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem hsB_z43 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_z43 : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_z43 := by decide +kernel
private theorem hRL_z43 : buildRInf 0 88 200 1 = rIL_z43 := by decide +kernel
private theorem hPK_z43_0 : pluckerChunk 56 17 17 7 73 0 9 cML_z43 rIL_z43 88 40 50 0 0 = (102722, 795086) := by decide +kernel
private theorem hPK_z43_1 : pluckerChunk 56 17 17 7 73 0 9 cML_z43 rIL_z43 88 40 10 102722 795086 = (136925, 1836410) := by decide +kernel
private theorem hPK_z43_2 : pluckerChunk 56 17 17 7 73 0 9 cML_z43 rIL_z43 88 10 0 136925 1836410 = (136925, 1836410) := by decide +kernel
private theorem hPK_z43 : pluckerUGFast 56 17 17 7 73 0 = (136925, 1836410) := by
  apply pluckerUGFast_of_chunk hMF_z43 hsB_z43 hML_z43 hRL_z43
  rw [show 17 + 73 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_z43_0]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_z43_1]
  exact hPK_z43_2
private def cML_v43 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_v43 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80]
private theorem hMF_v43 : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem hsB_v43 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_v43 : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_v43 := by decide +kernel
private theorem hRL_v43 : buildRInf 4 88 200 1 = rIL_v43 := by decide +kernel
private theorem hTS_v43 : triStatsFast 56 17 17 7 = (4268, 136972, 45800) := by decide +kernel
private theorem hTR_v43_0 : triRankChunk 41 17 17 7 57 0 0 = 51847 := by decide +kernel
private theorem hTR_v43 : triRankFastB 41 56 17 17 7 = 51847 := by
  apply triRankFastB_of_chunk
  exact hTR_v43_0
private theorem hPK_v43_0 : pluckerChunk 56 17 17 7 73 4 9 cML_v43 rIL_v43 88 40 50 0 0 = (86964, 1152454) := by decide +kernel
private theorem hPK_v43_1 : pluckerChunk 56 17 17 7 73 4 9 cML_v43 rIL_v43 88 40 10 86964 1152454 = (104814, 1791608) := by decide +kernel
private theorem hPK_v43_2 : pluckerChunk 56 17 17 7 73 4 9 cML_v43 rIL_v43 88 10 0 104814 1791608 = (104814, 1791608) := by decide +kernel
private theorem hPK_v43 : pluckerUGFast 56 17 17 7 73 4 = (104814, 1791608) := by
  apply pluckerUGFast_of_chunk hMF_v43 hsB_v43 hML_v43 hRL_v43
  rw [show 17 + 73 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_v43_0]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_v43_1]
  exact hPK_v43_2

theorem checked43_3201 : proved 3201 3429 device43 := by
  change skewCheck 3201 3429 229 0 ⟨41, 56, 17, 17, 7, 4, 63⟩ = true
  exact skewCheck_of_vals hTS_v43 hTR_v43 hPK_z43 hPK_v43 (by decide +kernel)

def device52 : Device := ⟨⟨32, 44, 12, 12, 4, 0, 230⟩, 229, 0⟩

private def cML_z52 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_z52 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_z52 : cFastB 12 12 4 56 12 12 = 45 := by decide +kernel
private theorem hsB_z52 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem hML_z52 : buildCMid 12 12 4 56 (nmin (44 + 1) 12) 0 = cML_z52 := by decide +kernel
private theorem hRL_z52 : buildRInf 0 45 200 1 = rIL_z52 := by decide +kernel
private theorem hPK_z52_0 : pluckerChunk 44 12 12 4 56 0 6 cML_z52 rIL_z52 45 40 28 0 0 = (40116, 373314) := by decide +kernel
private theorem hPK_z52_1 : pluckerChunk 44 12 12 4 56 0 6 cML_z52 rIL_z52 45 28 0 40116 373314 = (43569, 481753) := by decide +kernel
private theorem hPK_z52 : pluckerUGFast 44 12 12 4 56 0 = (43569, 481753) := by
  apply pluckerUGFast_of_chunk hMF_z52 hsB_z52 hML_z52 hRL_z52
  rw [show 12 + 56 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_z52_0]
  exact hPK_z52_1
private def cML_v52 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_v52 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_v52 : cFastB 12 12 4 56 12 12 = 45 := by decide +kernel
private theorem hsB_v52 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem hML_v52 : buildCMid 12 12 4 56 (nmin (44 + 1) 12) 0 = cML_v52 := by decide +kernel
private theorem hRL_v52 : buildRInf 0 45 200 1 = rIL_v52 := by decide +kernel
private theorem hTS_v52 : triStatsFast 44 12 12 4 = (1755, 43680, 12870) := by decide +kernel
private theorem hTR_v52_0 : triRankChunk 32 12 12 4 45 0 0 = 16900 := by decide +kernel
private theorem hTR_v52 : triRankFastB 32 44 12 12 4 = 16900 := by
  apply triRankFastB_of_chunk
  exact hTR_v52_0
private theorem hPK_v52_0 : pluckerChunk 44 12 12 4 56 0 6 cML_v52 rIL_v52 45 40 28 0 0 = (40116, 373314) := by decide +kernel
private theorem hPK_v52_1 : pluckerChunk 44 12 12 4 56 0 6 cML_v52 rIL_v52 45 28 0 40116 373314 = (43569, 481753) := by decide +kernel
private theorem hPK_v52 : pluckerUGFast 44 12 12 4 56 0 = (43569, 481753) := by
  apply pluckerUGFast_of_chunk hMF_v52 hsB_v52 hML_v52 hRL_v52
  rw [show 12 + 56 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_v52_0]
  exact hPK_v52_1

theorem checked52_2601 : proved 2601 2900 device52 := by
  change skewCheck 2601 2900 229 0 ⟨32, 44, 12, 12, 4, 0, 230⟩ = true
  exact skewCheck_of_vals hTS_v52 hTR_v52 hPK_z52 hPK_v52 (by decide +kernel)


end Koala7039.Projection
