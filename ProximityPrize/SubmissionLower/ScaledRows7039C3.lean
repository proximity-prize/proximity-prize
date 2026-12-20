import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet3 : Device := ⟨⟨135, 185, 54, 54, 19, 36, 395⟩, 8500000, 19⟩

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 470, 490, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714, 717, 719]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690]
private theorem hMF_z3 : cFastB 54 54 19 239 54 54 = 720 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 720 = 26 := by decide +kernel
private theorem hML_z3 : buildCMid 54 54 19 239 (nmin (185 + 1) 54) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 19 720 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 185 54 54 19 239 19 26 cML_z3 rIL_z3 720 40 253 0 0 = (883351, 20332527) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 185 54 54 19 239 19 26 cML_z3 rIL_z3 720 40 213 883351 20332527 = (4223862, 135655226) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 185 54 54 19 239 19 26 cML_z3 rIL_z3 720 40 173 4223862 135655226 = (6731862, 313345026) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 185 54 54 19 239 19 26 cML_z3 rIL_z3 720 40 133 6731862 313345026 = (8087862, 462426826) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 185 54 54 19 239 19 26 cML_z3 rIL_z3 720 40 93 8087862 462426826 = (8373557, 503811735) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 185 54 54 19 239 19 26 cML_z3 rIL_z3 720 40 53 8373557 503811735 = (8373557, 503811735) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 185 54 54 19 239 19 26 cML_z3 rIL_z3 720 40 13 8373557 503811735 = (8373557, 503811735) := by decide +kernel
private theorem hPK_z3_7 : pluckerChunk 185 54 54 19 239 19 26 cML_z3 rIL_z3 720 13 0 8373557 503811735 = (8373557, 503811735) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 185 54 54 19 239 19 = (8373557, 503811735) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 54 + 239 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_6]
  exact hPK_z3_7
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 470, 490, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714, 717, 719]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675]
private theorem hMF_v3 : cFastB 54 54 19 239 54 54 = 720 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 720 = 26 := by decide +kernel
private theorem hML_v3 : buildCMid 54 54 19 239 (nmin (185 + 1) 54) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 36 720 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 185 54 54 19 = (114480, 12084060, 3865410) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 135 54 54 19 80 106 0 = 544280 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 135 54 54 19 80 26 544280 = 4151985 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 135 54 54 19 26 0 4151985 = 4526590 := by decide +kernel
private theorem hTR_v3 : triRankFastB 135 185 54 54 19 = 4526590 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 185 54 54 19 239 36 26 cML_v3 rIL_v3 720 40 253 0 0 = (782201, 31306231) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 185 54 54 19 239 36 26 cML_v3 rIL_v3 720 40 213 782201 31306231 = (3661827, 180207320) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 185 54 54 19 239 36 26 cML_v3 rIL_v3 720 40 173 3661827 180207320 = (5667627, 356858720) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 185 54 54 19 239 36 26 cML_v3 rIL_v3 720 40 133 5667627 356858720 = (6522342, 464844256) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 185 54 54 19 239 36 26 cML_v3 rIL_v3 720 40 93 6522342 464844256 = (6574047, 473108364) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 185 54 54 19 239 36 26 cML_v3 rIL_v3 720 40 53 6574047 473108364 = (6574047, 473108364) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 185 54 54 19 239 36 26 cML_v3 rIL_v3 720 40 13 6574047 473108364 = (6574047, 473108364) := by decide +kernel
private theorem hPK_v3_7 : pluckerChunk 185 54 54 19 239 36 26 cML_v3 rIL_v3 720 13 0 6574047 473108364 = (6574047, 473108364) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 185 54 54 19 239 36 = (6574047, 473108364) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 54 + 239 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_6]
  exact hPK_v3_7

theorem entry3_2341 : proved 2341 2600 sheet3 := by
  change skewCheck 2341 2600 8500000 19 ⟨135, 185, 54, 54, 19, 36, 395⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

def sheet31 : Device := ⟨⟨90, 124, 33, 33, 13, 20, 389⟩, 25000000, 13⟩

private def cML_z31 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 216, 228, 239, 249, 258, 266, 273, 279, 284, 288, 291, 293]
private def rIL_z31 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279]
private theorem hMF_z31 : cFastB 33 33 13 157 33 33 = 294 := by decide +kernel
private theorem hsB_z31 : Nat.sqrt 294 = 17 := by decide +kernel
private theorem hML_z31 : buildCMid 33 33 13 157 (nmin (124 + 1) 33) 0 = cML_z31 := by decide +kernel
private theorem hRL_z31 : buildRInf 13 294 200 1 = rIL_z31 := by decide +kernel
private theorem hPK_z31_0 : pluckerChunk 124 33 33 13 157 13 17 cML_z31 rIL_z31 294 40 150 0 0 = (508848, 9168157) := by decide +kernel
private theorem hPK_z31_1 : pluckerChunk 124 33 33 13 157 13 17 cML_z31 rIL_z31 294 40 110 508848 9168157 = (1265728, 41179737) := by decide +kernel
private theorem hPK_z31_2 : pluckerChunk 124 33 33 13 157 13 17 cML_z31 rIL_z31 294 40 70 1265728 41179737 = (1552618, 63926714) := by decide +kernel
private theorem hPK_z31_3 : pluckerChunk 124 33 33 13 157 13 17 cML_z31 rIL_z31 294 40 30 1552618 63926714 = (1558453, 64570157) := by decide +kernel
private theorem hPK_z31_4 : pluckerChunk 124 33 33 13 157 13 17 cML_z31 rIL_z31 294 30 0 1558453 64570157 = (1558453, 64570157) := by decide +kernel
private theorem hPK_z31 : pluckerUGFast 124 33 33 13 157 13 = (1558453, 64570157) := by
  apply pluckerUGFast_of_chunk hMF_z31 hsB_z31 hML_z31 hRL_z31
  rw [show 33 + 157 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_z31_0]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_z31_1]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_z31_2]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_z31_3]
  exact hPK_z31_4
private def cML_v31 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 216, 228, 239, 249, 258, 266, 273, 279, 284, 288, 291, 293]
private def rIL_v31 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem hMF_v31 : cFastB 33 33 13 157 33 33 = 294 := by decide +kernel
private theorem hsB_v31 : Nat.sqrt 294 = 17 := by decide +kernel
private theorem hML_v31 : buildCMid 33 33 13 157 (nmin (124 + 1) 33) 0 = cML_v31 := by decide +kernel
private theorem hRL_v31 : buildRInf 20 294 200 1 = rIL_v31 := by decide +kernel
private theorem hTS_v31 : triStatsFast 124 33 33 13 = (31899, 2233126, 668752) := by decide +kernel
private theorem hTR_v31_0 : triRankChunk 90 33 33 13 80 45 0 = 341775 := by decide +kernel
private theorem hTR_v31_1 : triRankChunk 90 33 33 13 45 0 341775 = 850199 := by decide +kernel
private theorem hTR_v31 : triRankFastB 90 124 33 33 13 = 850199 := by
  apply triRankFastB_of_chunk
  rw [show 124 + 1 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_v31_0]
  exact hTR_v31_1
private theorem hPK_v31_0 : pluckerChunk 124 33 33 13 157 20 17 cML_v31 rIL_v31 294 40 150 0 0 = (470431, 11788338) := by decide +kernel
private theorem hPK_v31_1 : pluckerChunk 124 33 33 13 157 20 17 cML_v31 rIL_v31 294 40 110 470431 11788338 = (1142991, 44911478) := by decide +kernel
private theorem hPK_v31_2 : pluckerChunk 124 33 33 13 157 20 17 cML_v31 rIL_v31 294 40 70 1142991 44911478 = (1349247, 62410062) := by decide +kernel
private theorem hPK_v31_3 : pluckerChunk 124 33 33 13 157 20 17 cML_v31 rIL_v31 294 40 30 1349247 62410062 = (1349495, 62439441) := by decide +kernel
private theorem hPK_v31_4 : pluckerChunk 124 33 33 13 157 20 17 cML_v31 rIL_v31 294 30 0 1349495 62439441 = (1349495, 62439441) := by decide +kernel
private theorem hPK_v31 : pluckerUGFast 124 33 33 13 157 20 = (1349495, 62439441) := by
  apply pluckerUGFast_of_chunk hMF_v31 hsB_v31 hML_v31 hRL_v31
  rw [show 33 + 157 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_v31_0]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_v31_1]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_v31_2]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_v31_3]
  exact hPK_v31_4

theorem entry31_3201 : proved 3201 3429 sheet31 := by
  change skewCheck 3201 3429 25000000 13 ⟨90, 124, 33, 33, 13, 20, 389⟩ = true
  exact skewCheck_of_vals hTS_v31 hTR_v31 hPK_z31 hPK_v31 (by decide +kernel)

def sheet59 : Device := ⟨⟨75, 102, 32, 32, 13, 15, 79⟩, 319, 0⟩

private def cML_z59 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_z59 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272]
private theorem hMF_z59 : cFastB 32 32 13 134 32 32 = 280 := by decide +kernel
private theorem hsB_z59 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_z59 : buildCMid 32 32 13 134 (nmin (102 + 1) 32) 0 = cML_z59 := by decide +kernel
private theorem hRL_z59 : buildRInf 0 280 200 1 = rIL_z59 := by decide +kernel
private theorem hPK_z59_0 : pluckerChunk 102 32 32 13 134 0 16 cML_z59 rIL_z59 280 40 126 0 0 = (456106, 2026625) := by decide +kernel
private theorem hPK_z59_1 : pluckerChunk 102 32 32 13 134 0 16 cML_z59 rIL_z59 280 40 86 456106 2026625 = (1157723, 17804764) := by decide +kernel
private theorem hPK_z59_2 : pluckerChunk 102 32 32 13 134 0 16 cML_z59 rIL_z59 280 40 46 1157723 17804764 = (1421688, 33096981) := by decide +kernel
private theorem hPK_z59_3 : pluckerChunk 102 32 32 13 134 0 16 cML_z59 rIL_z59 280 40 6 1421688 33096981 = (1429227, 33755821) := by decide +kernel
private theorem hPK_z59_4 : pluckerChunk 102 32 32 13 134 0 16 cML_z59 rIL_z59 280 6 0 1429227 33755821 = (1429227, 33755821) := by decide +kernel
private theorem hPK_z59 : pluckerUGFast 102 32 32 13 134 0 = (1429227, 33755821) := by
  apply pluckerUGFast_of_chunk hMF_z59 hsB_z59 hML_z59 hRL_z59
  rw [show 32 + 134 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_z59_0]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_z59_1]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_z59_2]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_z59_3]
  exact hPK_z59_4
private def cML_v59 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_v59 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265]
private theorem hMF_v59 : cFastB 32 32 13 134 32 32 = 280 := by decide +kernel
private theorem hsB_v59 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_v59 : buildCMid 32 32 13 134 (nmin (102 + 1) 32) 0 = cML_v59 := by decide +kernel
private theorem hRL_v59 : buildRInf 15 280 200 1 = rIL_v59 := by decide +kernel
private theorem hTS_v59 : triStatsFast 102 32 32 13 = (24360, 1430310, 494655) := by decide +kernel
private theorem hTR_v59_0 : triRankChunk 75 32 32 13 80 23 0 = 411204 := by decide +kernel
private theorem hTR_v59_1 : triRankChunk 75 32 32 13 23 0 411204 = 536144 := by decide +kernel
private theorem hTR_v59 : triRankFastB 75 102 32 32 13 = 536144 := by
  apply triRankFastB_of_chunk
  rw [show 102 + 1 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_v59_0]
  exact hTR_v59_1
private theorem hPK_v59_0 : pluckerChunk 102 32 32 13 134 15 16 cML_v59 rIL_v59 280 40 126 0 0 = (370918, 7513717) := by decide +kernel
private theorem hPK_v59_1 : pluckerChunk 102 32 32 13 134 15 16 cML_v59 rIL_v59 280 40 86 370918 7513717 = (817918, 27226717) := by decide +kernel
private theorem hPK_v59_2 : pluckerChunk 102 32 32 13 134 15 16 cML_v59 rIL_v59 280 40 46 817918 27226717 = (876368, 31648575) := by decide +kernel
private theorem hPK_v59_3 : pluckerChunk 102 32 32 13 134 15 16 cML_v59 rIL_v59 280 40 6 876368 31648575 = (876368, 31648575) := by decide +kernel
private theorem hPK_v59_4 : pluckerChunk 102 32 32 13 134 15 16 cML_v59 rIL_v59 280 6 0 876368 31648575 = (876368, 31648575) := by decide +kernel
private theorem hPK_v59 : pluckerUGFast 102 32 32 13 134 15 = (876368, 31648575) := by
  apply pluckerUGFast_of_chunk hMF_v59 hsB_v59 hML_v59 hRL_v59
  rw [show 32 + 134 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_v59_0]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_v59_1]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_v59_2]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_v59_3]
  exact hPK_v59_4

theorem entry59_2601 : proved 2601 2750 sheet59 := by
  change skewCheck 2601 2750 319 0 ⟨75, 102, 32, 32, 13, 15, 79⟩ = true
  exact skewCheck_of_vals hTS_v59 hTR_v59 hPK_z59 hPK_v59 (by decide +kernel)

def sheet87 : Device := ⟨⟨66, 90, 27, 27, 10, 3, 131⟩, 8500000, 10⟩

private def cML_z87 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_z87 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196]
private theorem hMF_z87 : cFastB 27 27 10 117 27 27 = 198 := by decide +kernel
private theorem hsB_z87 : Nat.sqrt 198 = 14 := by decide +kernel
private theorem hML_z87 : buildCMid 27 27 10 117 (nmin (90 + 1) 27) 0 = cML_z87 := by decide +kernel
private theorem hRL_z87 : buildRInf 10 198 200 1 = rIL_z87 := by decide +kernel
private theorem hPK_z87_0 : pluckerChunk 90 27 27 10 117 10 14 cML_z87 rIL_z87 198 40 104 0 0 = (278086, 4645544) := by decide +kernel
private theorem hPK_z87_1 : pluckerChunk 90 27 27 10 117 10 14 cML_z87 rIL_z87 198 40 64 278086 4645544 = (523686, 15089361) := by decide +kernel
private theorem hPK_z87_2 : pluckerChunk 90 27 27 10 117 10 14 cML_z87 rIL_z87 198 40 24 523686 15089361 = (537285, 16075441) := by decide +kernel
private theorem hPK_z87_3 : pluckerChunk 90 27 27 10 117 10 14 cML_z87 rIL_z87 198 24 0 537285 16075441 = (537285, 16075441) := by decide +kernel
private theorem hPK_z87 : pluckerUGFast 90 27 27 10 117 10 = (537285, 16075441) := by
  apply pluckerUGFast_of_chunk hMF_z87 hsB_z87 hML_z87 hRL_z87
  rw [show 27 + 117 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_z87_0]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_z87_1]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_z87_2]
  exact hPK_z87_3
private def cML_v87 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_v87 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192]
private theorem hMF_v87 : cFastB 27 27 10 117 27 27 = 198 := by decide +kernel
private theorem hsB_v87 : Nat.sqrt 198 = 14 := by decide +kernel
private theorem hML_v87 : buildCMid 27 27 10 117 (nmin (90 + 1) 27) 0 = cML_v87 := by decide +kernel
private theorem hRL_v87 : buildRInf 3 198 200 1 = rIL_v87 := by decide +kernel
private theorem hTS_v87 : triStatsFast 90 27 27 10 = (15345, 790449, 259523) := by decide +kernel
private theorem hTR_v87_0 : triRankChunk 66 27 27 10 80 11 0 = 282355 := by decide +kernel
private theorem hTR_v87_1 : triRankChunk 66 27 27 10 11 0 282355 = 299086 := by decide +kernel
private theorem hTR_v87 : triRankFastB 66 90 27 27 10 = 299086 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_v87_0]
  exact hTR_v87_1
private theorem hPK_v87_0 : pluckerChunk 90 27 27 10 117 3 14 cML_v87 rIL_v87 198 40 104 0 0 = (313526, 2800241) := by decide +kernel
private theorem hPK_v87_1 : pluckerChunk 90 27 27 10 117 3 14 cML_v87 rIL_v87 198 40 64 313526 2800241 = (637149, 13619208) := by decide +kernel
private theorem hPK_v87_2 : pluckerChunk 90 27 27 10 117 3 14 cML_v87 rIL_v87 198 40 24 637149 13619208 = (683514, 16620379) := by decide +kernel
private theorem hPK_v87_3 : pluckerChunk 90 27 27 10 117 3 14 cML_v87 rIL_v87 198 24 0 683514 16620379 = (683514, 16620379) := by decide +kernel
private theorem hPK_v87 : pluckerUGFast 90 27 27 10 117 3 = (683514, 16620379) := by
  apply pluckerUGFast_of_chunk hMF_v87 hsB_v87 hML_v87 hRL_v87
  rw [show 27 + 117 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_v87_0]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_v87_1]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_v87_2]
  exact hPK_v87_3

theorem entry87_2341 : proved 2341 2600 sheet87 := by
  change skewCheck 2341 2600 8500000 10 ⟨66, 90, 27, 27, 10, 3, 131⟩ = true
  exact skewCheck_of_vals hTS_v87 hTR_v87 hPK_z87 hPK_v87 (by decide +kernel)

def sheet115 : Device := ⟨⟨57, 78, 22, 22, 7, 2, 148⟩, 8500000, 7⟩

private def cML_z115 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 100, 107, 113, 118, 122, 125, 127]
private def rIL_z115 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem hMF_z115 : cFastB 22 22 7 100 22 22 = 128 := by decide +kernel
private theorem hsB_z115 : Nat.sqrt 128 = 11 := by decide +kernel
private theorem hML_z115 : buildCMid 22 22 7 100 (nmin (78 + 1) 22) 0 = cML_z115 := by decide +kernel
private theorem hRL_z115 : buildRInf 7 128 200 1 = rIL_z115 := by decide +kernel
private theorem hPK_z115_0 : pluckerChunk 78 22 22 7 100 7 11 cML_z115 rIL_z115 128 40 82 0 0 = (177100, 2726753) := by decide +kernel
private theorem hPK_z115_1 : pluckerChunk 78 22 22 7 100 7 11 cML_z115 rIL_z115 128 40 42 177100 2726753 = (279790, 7019995) := by decide +kernel
private theorem hPK_z115_2 : pluckerChunk 78 22 22 7 100 7 11 cML_z115 rIL_z115 128 40 2 279790 7019995 = (280096, 7042131) := by decide +kernel
private theorem hPK_z115_3 : pluckerChunk 78 22 22 7 100 7 11 cML_z115 rIL_z115 128 2 0 280096 7042131 = (280096, 7042131) := by decide +kernel
private theorem hPK_z115 : pluckerUGFast 78 22 22 7 100 7 = (280096, 7042131) := by
  apply pluckerUGFast_of_chunk hMF_z115 hsB_z115 hML_z115 hRL_z115
  rw [show 22 + 100 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_z115_0]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_z115_1]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_z115_2]
  exact hPK_z115_3
private def cML_v115 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 100, 107, 113, 118, 122, 125, 127]
private def rIL_v115 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem hMF_v115 : cFastB 22 22 7 100 22 22 = 128 := by decide +kernel
private theorem hsB_v115 : Nat.sqrt 128 = 11 := by decide +kernel
private theorem hML_v115 : buildCMid 22 22 7 100 (nmin (78 + 1) 22) 0 = cML_v115 := by decide +kernel
private theorem hRL_v115 : buildRInf 2 128 200 1 = rIL_v115 := by decide +kernel
private theorem hTS_v115 : triStatsFast 78 22 22 7 = (8704, 385632, 117104) := by decide +kernel
private theorem hTR_v115_0 : triRankChunk 57 22 22 7 79 0 0 = 147856 := by decide +kernel
private theorem hTR_v115 : triRankFastB 57 78 22 22 7 = 147856 := by
  apply triRankFastB_of_chunk
  exact hTR_v115_0
private theorem hPK_v115_0 : pluckerChunk 78 22 22 7 100 2 11 cML_v115 rIL_v115 128 40 82 0 0 = (197883, 1867154) := by decide +kernel
private theorem hPK_v115_1 : pluckerChunk 78 22 22 7 100 2 11 cML_v115 rIL_v115 128 40 42 197883 1867154 = (338379, 6894149) := by decide +kernel
private theorem hPK_v115_2 : pluckerChunk 78 22 22 7 100 2 11 cML_v115 rIL_v115 128 40 2 338379 6894149 = (343328, 7215036) := by decide +kernel
private theorem hPK_v115_3 : pluckerChunk 78 22 22 7 100 2 11 cML_v115 rIL_v115 128 2 0 343328 7215036 = (343328, 7215036) := by decide +kernel
private theorem hPK_v115 : pluckerUGFast 78 22 22 7 100 2 = (343328, 7215036) := by
  apply pluckerUGFast_of_chunk hMF_v115 hsB_v115 hML_v115 hRL_v115
  rw [show 22 + 100 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_v115_0]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_v115_1]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_v115_2]
  exact hPK_v115_3

theorem entry115_2601 : proved 2601 2750 sheet115 := by
  change skewCheck 2601 2750 8500000 7 ⟨57, 78, 22, 22, 7, 2, 148⟩ = true
  exact skewCheck_of_vals hTS_v115 hTR_v115 hPK_z115 hPK_v115 (by decide +kernel)

def sheet143 : Device := ⟨⟨49, 67, 20, 20, 8, 1, 87⟩, 119, 1⟩

private def cML_z143 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_z143 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem hMF_z143 : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem hsB_z143 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem hML_z143 : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_z143 := by decide +kernel
private theorem hRL_z143 : buildRInf 1 117 200 1 = rIL_z143 := by decide +kernel
private theorem hPK_z143_0 : pluckerChunk 67 20 20 8 87 1 10 cML_z143 rIL_z143 117 40 67 0 0 = (157349, 1317414) := by decide +kernel
private theorem hPK_z143_1 : pluckerChunk 67 20 20 8 87 1 10 cML_z143 rIL_z143 117 40 27 157349 1317414 = (242689, 4130997) := by decide +kernel
private theorem hPK_z143_2 : pluckerChunk 67 20 20 8 87 1 10 cML_z143 rIL_z143 117 27 0 242689 4130997 = (242888, 4143363) := by decide +kernel
private theorem hPK_z143 : pluckerUGFast 67 20 20 8 87 1 = (242888, 4143363) := by
  apply pluckerUGFast_of_chunk hMF_z143 hsB_z143 hML_z143 hRL_z143
  rw [show 20 + 87 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_z143_0]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_z143_1]
  exact hPK_z143_2
private def cML_v143 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_v143 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem hMF_v143 : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem hsB_v143 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem hML_v143 : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_v143 := by decide +kernel
private theorem hRL_v143 : buildRInf 1 117 200 1 = rIL_v143 := by decide +kernel
private theorem hTS_v143 : triStatsFast 67 20 20 8 = (6786, 260052, 85626) := by decide +kernel
private theorem hTR_v143_0 : triRankChunk 49 20 20 8 68 0 0 = 98324 := by decide +kernel
private theorem hTR_v143 : triRankFastB 49 67 20 20 8 = 98324 := by
  apply triRankFastB_of_chunk
  exact hTR_v143_0
private theorem hPK_v143_0 : pluckerChunk 67 20 20 8 87 1 10 cML_v143 rIL_v143 117 40 67 0 0 = (157349, 1317414) := by decide +kernel
private theorem hPK_v143_1 : pluckerChunk 67 20 20 8 87 1 10 cML_v143 rIL_v143 117 40 27 157349 1317414 = (242689, 4130997) := by decide +kernel
private theorem hPK_v143_2 : pluckerChunk 67 20 20 8 87 1 10 cML_v143 rIL_v143 117 27 0 242689 4130997 = (242888, 4143363) := by decide +kernel
private theorem hPK_v143 : pluckerUGFast 67 20 20 8 87 1 = (242888, 4143363) := by
  apply pluckerUGFast_of_chunk hMF_v143 hsB_v143 hML_v143 hRL_v143
  rw [show 20 + 87 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_v143_0]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_v143_1]
  exact hPK_v143_2

theorem entry143_2341 : proved 2341 2600 sheet143 := by
  change skewCheck 2341 2600 119 1 ⟨49, 67, 20, 20, 8, 1, 87⟩ = true
  exact skewCheck_of_vals hTS_v143 hTR_v143 hPK_z143 hPK_v143 (by decide +kernel)

def sheet171 : Device := ⟨⟨41, 56, 17, 17, 7, 3, 71⟩, 319, 0⟩

private def cML_z171 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_z171 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem hMF_z171 : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem hsB_z171 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_z171 : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_z171 := by decide +kernel
private theorem hRL_z171 : buildRInf 0 88 200 1 = rIL_z171 := by decide +kernel
private theorem hPK_z171_0 : pluckerChunk 56 17 17 7 73 0 9 cML_z171 rIL_z171 88 40 50 0 0 = (102722, 795086) := by decide +kernel
private theorem hPK_z171_1 : pluckerChunk 56 17 17 7 73 0 9 cML_z171 rIL_z171 88 40 10 102722 795086 = (136925, 1836410) := by decide +kernel
private theorem hPK_z171_2 : pluckerChunk 56 17 17 7 73 0 9 cML_z171 rIL_z171 88 10 0 136925 1836410 = (136925, 1836410) := by decide +kernel
private theorem hPK_z171 : pluckerUGFast 56 17 17 7 73 0 = (136925, 1836410) := by
  apply pluckerUGFast_of_chunk hMF_z171 hsB_z171 hML_z171 hRL_z171
  rw [show 17 + 73 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_z171_0]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_z171_1]
  exact hPK_z171_2
private def cML_v171 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_v171 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82]
private theorem hMF_v171 : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem hsB_v171 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_v171 : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_v171 := by decide +kernel
private theorem hRL_v171 : buildRInf 3 88 200 1 = rIL_v171 := by decide +kernel
private theorem hTS_v171 : triStatsFast 56 17 17 7 = (4268, 136972, 45800) := by decide +kernel
private theorem hTR_v171_0 : triRankChunk 41 17 17 7 57 0 0 = 51847 := by decide +kernel
private theorem hTR_v171 : triRankFastB 41 56 17 17 7 = 51847 := by
  apply triRankFastB_of_chunk
  exact hTR_v171_0
private theorem hPK_v171_0 : pluckerChunk 56 17 17 7 73 3 9 cML_v171 rIL_v171 88 40 50 0 0 = (90312, 1088887) := by decide +kernel
private theorem hPK_v171_1 : pluckerChunk 56 17 17 7 73 3 9 cML_v171 rIL_v171 88 40 10 90312 1088887 = (110929, 1805356) := by decide +kernel
private theorem hPK_v171_2 : pluckerChunk 56 17 17 7 73 3 9 cML_v171 rIL_v171 88 10 0 110929 1805356 = (110929, 1805356) := by decide +kernel
private theorem hPK_v171 : pluckerUGFast 56 17 17 7 73 3 = (110929, 1805356) := by
  apply pluckerUGFast_of_chunk hMF_v171 hsB_v171 hML_v171 hRL_v171
  rw [show 17 + 73 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_v171_0]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_v171_1]
  exact hPK_v171_2

theorem entry171_2751 : proved 2751 2900 sheet171 := by
  change skewCheck 2751 2900 319 0 ⟨41, 56, 17, 17, 7, 3, 71⟩ = true
  exact skewCheck_of_vals hTS_v171 hTR_v171 hPK_z171 hPK_v171 (by decide +kernel)

def sheet199 : Device := ⟨⟨35, 48, 14, 14, 5, 1, 66⟩, 319, 0⟩

private def cML_z199 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_z199 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem hMF_z199 : cFastB 14 14 5 62 14 14 = 60 := by decide +kernel
private theorem hsB_z199 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem hML_z199 : buildCMid 14 14 5 62 (nmin (48 + 1) 14) 0 = cML_z199 := by decide +kernel
private theorem hRL_z199 : buildRInf 0 60 200 1 = rIL_z199 := by decide +kernel
private theorem hPK_z199_0 : pluckerChunk 48 14 14 5 62 0 7 cML_z199 rIL_z199 60 40 36 0 0 = (59405, 519372) := by decide +kernel
private theorem hPK_z199_1 : pluckerChunk 48 14 14 5 62 0 7 cML_z199 rIL_z199 60 36 0 59405 519372 = (68845, 809997) := by decide +kernel
private theorem hPK_z199 : pluckerUGFast 48 14 14 5 62 0 = (68845, 809997) := by
  apply pluckerUGFast_of_chunk hMF_z199 hsB_z199 hML_z199 hRL_z199
  rw [show 14 + 62 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_z199_0]
  exact hPK_z199_1
private def cML_v199 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_v199 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem hMF_v199 : cFastB 14 14 5 62 14 14 = 60 := by decide +kernel
private theorem hsB_v199 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem hML_v199 : buildCMid 14 14 5 62 (nmin (48 + 1) 14) 0 = cML_v199 := by decide +kernel
private theorem hRL_v199 : buildRInf 1 60 200 1 = rIL_v199 := by decide +kernel
private theorem hTS_v199 : triStatsFast 48 14 14 5 = (2520, 68965, 21800) := by decide +kernel
private theorem hTR_v199_0 : triRankChunk 35 14 14 5 49 0 0 = 26280 := by decide +kernel
private theorem hTR_v199 : triRankFastB 35 48 14 14 5 = 26280 := by
  apply triRankFastB_of_chunk
  exact hTR_v199_0
private theorem hPK_v199_0 : pluckerChunk 48 14 14 5 62 1 7 cML_v199 rIL_v199 60 40 36 0 0 = (55871, 575400) := by decide +kernel
private theorem hPK_v199_1 : pluckerChunk 48 14 14 5 62 1 7 cML_v199 rIL_v199 60 36 0 55871 575400 = (62961, 805446) := by decide +kernel
private theorem hPK_v199 : pluckerUGFast 48 14 14 5 62 1 = (62961, 805446) := by
  apply pluckerUGFast_of_chunk hMF_v199 hsB_v199 hML_v199 hRL_v199
  rw [show 14 + 62 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_v199_0]
  exact hPK_v199_1

theorem entry199_2901 : proved 2901 3200 sheet199 := by
  change skewCheck 2901 3200 319 0 ⟨35, 48, 14, 14, 5, 1, 66⟩ = true
  exact skewCheck_of_vals hTS_v199 hTR_v199 hPK_z199 hPK_v199 (by decide +kernel)

def sheet227 : Device := ⟨⟨29, 40, 11, 11, 4, 0, 199⟩, 319, 0⟩

private def cML_z227 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_z227 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem hMF_z227 : cFastB 11 11 4 51 11 11 = 40 := by decide +kernel
private theorem hsB_z227 : Nat.sqrt 40 = 6 := by decide +kernel
private theorem hML_z227 : buildCMid 11 11 4 51 (nmin (40 + 1) 11) 0 = cML_z227 := by decide +kernel
private theorem hRL_z227 : buildRInf 0 40 200 1 = rIL_z227 := by decide +kernel
private theorem hPK_z227_0 : pluckerChunk 40 11 11 4 51 0 6 cML_z227 rIL_z227 40 40 22 0 0 = (30837, 283621) := by decide +kernel
private theorem hPK_z227_1 : pluckerChunk 40 11 11 4 51 0 6 cML_z227 rIL_z227 40 22 0 30837 283621 = (32126, 323562) := by decide +kernel
private theorem hPK_z227 : pluckerUGFast 40 11 11 4 51 0 = (32126, 323562) := by
  apply pluckerUGFast_of_chunk hMF_z227 hsB_z227 hML_z227 hRL_z227
  rw [show 11 + 51 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_z227_0]
  exact hPK_z227_1
private def cML_v227 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_v227 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem hMF_v227 : cFastB 11 11 4 51 11 11 = 40 := by decide +kernel
private theorem hsB_v227 : Nat.sqrt 40 = 6 := by decide +kernel
private theorem hML_v227 : buildCMid 11 11 4 51 (nmin (40 + 1) 11) 0 = cML_v227 := by decide +kernel
private theorem hRL_v227 : buildRInf 0 40 200 1 = rIL_v227 := by decide +kernel
private theorem hTS_v227 : triStatsFast 40 11 11 4 = (1420, 32160, 9650) := by decide +kernel
private theorem hTR_v227_0 : triRankChunk 29 11 11 4 41 0 0 = 12350 := by decide +kernel
private theorem hTR_v227 : triRankFastB 29 40 11 11 4 = 12350 := by
  apply triRankFastB_of_chunk
  exact hTR_v227_0
private theorem hPK_v227_0 : pluckerChunk 40 11 11 4 51 0 6 cML_v227 rIL_v227 40 40 22 0 0 = (30837, 283621) := by decide +kernel
private theorem hPK_v227_1 : pluckerChunk 40 11 11 4 51 0 6 cML_v227 rIL_v227 40 22 0 30837 283621 = (32126, 323562) := by decide +kernel
private theorem hPK_v227 : pluckerUGFast 40 11 11 4 51 0 = (32126, 323562) := by
  apply pluckerUGFast_of_chunk hMF_v227 hsB_v227 hML_v227 hRL_v227
  rw [show 11 + 51 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_v227_0]
  exact hPK_v227_1

theorem entry227_2751 : proved 2751 2900 sheet227 := by
  change skewCheck 2751 2900 319 0 ⟨29, 40, 11, 11, 4, 0, 199⟩ = true
  exact skewCheck_of_vals hTS_v227 hTR_v227 hPK_z227 hPK_v227 (by decide +kernel)


end Koala7039.Projection.Cases
