import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet5 : Device := ⟨⟨121, 166, 48, 48, 20, 28, 411⟩, 25000000, 20⟩

private def cML_z5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 419, 438, 456, 473, 489, 504, 518, 531, 543, 554, 564, 573, 581, 588, 594, 599, 603, 606, 608]
private def rIL_z5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595]
private theorem hMF_z5 : cFastB 48 48 20 214 48 48 = 609 := by decide +kernel
private theorem hsB_z5 : Nat.sqrt 609 = 24 := by decide +kernel
private theorem hML_z5 : buildCMid 48 48 20 214 (nmin (166 + 1) 48) 0 = cML_z5 := by decide +kernel
private theorem hRL_z5 : buildRInf 20 609 200 1 = rIL_z5 := by decide +kernel
private theorem hPK_z5_0 : pluckerChunk 166 48 48 20 214 20 24 cML_z5 rIL_z5 609 40 222 0 0 = (764351, 18363098) := by decide +kernel
private theorem hPK_z5_1 : pluckerChunk 166 48 48 20 214 20 24 cML_z5 rIL_z5 609 40 182 764351 18363098 = (3227277, 112491589) := by decide +kernel
private theorem hPK_z5_2 : pluckerChunk 166 48 48 20 214 20 24 cML_z5 rIL_z5 609 40 142 3227277 112491589 = (4814457, 233513469) := by decide +kernel
private theorem hPK_z5_3 : pluckerChunk 166 48 48 20 214 20 24 cML_z5 rIL_z5 609 40 102 4814457 233513469 = (5429638, 303498597) := by decide +kernel
private theorem hPK_z5_4 : pluckerChunk 166 48 48 20 214 20 24 cML_z5 rIL_z5 609 40 62 5429638 303498597 = (5449812, 306454901) := by decide +kernel
private theorem hPK_z5_5 : pluckerChunk 166 48 48 20 214 20 24 cML_z5 rIL_z5 609 40 22 5449812 306454901 = (5449812, 306454901) := by decide +kernel
private theorem hPK_z5_6 : pluckerChunk 166 48 48 20 214 20 24 cML_z5 rIL_z5 609 22 0 5449812 306454901 = (5449812, 306454901) := by decide +kernel
private theorem hPK_z5 : pluckerUGFast 166 48 48 20 214 20 = (5449812, 306454901) := by
  apply pluckerUGFast_of_chunk hMF_z5 hsB_z5 hML_z5 hRL_z5
  rw [show 48 + 214 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_0]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_1]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_2]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_3]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_4]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_5]
  exact hPK_z5_6
private def cML_v5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 419, 438, 456, 473, 489, 504, 518, 531, 543, 554, 564, 573, 581, 588, 594, 599, 603, 606, 608]
private def rIL_v5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588]
private theorem hMF_v5 : cFastB 48 48 20 214 48 48 = 609 := by decide +kernel
private theorem hsB_v5 : Nat.sqrt 609 = 24 := by decide +kernel
private theorem hML_v5 : buildCMid 48 48 20 214 (nmin (166 + 1) 48) 0 = cML_v5 := by decide +kernel
private theorem hRL_v5 : buildRInf 28 609 200 1 = rIL_v5 := by decide +kernel
private theorem hTS_v5 : triStatsFast 166 48 48 20 = (87087, 8240785, 2675778) := by decide +kernel
private theorem hTR_v5_0 : triRankChunk 121 48 48 20 80 87 0 = 519981 := by decide +kernel
private theorem hTR_v5_1 : triRankChunk 121 48 48 20 80 7 519981 = 3075677 := by decide +kernel
private theorem hTR_v5_2 : triRankChunk 121 48 48 20 7 0 3075677 = 3085463 := by decide +kernel
private theorem hTR_v5 : triRankFastB 121 166 48 48 20 = 3085463 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_1]
  exact hTR_v5_2
private theorem hPK_v5_0 : pluckerChunk 166 48 48 20 214 28 24 cML_v5 rIL_v5 609 40 222 0 0 = (716751, 22955994) := by decide +kernel
private theorem hPK_v5_1 : pluckerChunk 166 48 48 20 214 28 24 cML_v5 rIL_v5 609 40 182 716751 22955994 = (2987927, 128049205) := by decide +kernel
private theorem hPK_v5_2 : pluckerChunk 166 48 48 20 214 28 24 cML_v5 rIL_v5 609 40 142 2987927 128049205 = (4376307, 244956205) := by decide +kernel
private theorem hPK_v5_3 : pluckerChunk 166 48 48 20 214 28 24 cML_v5 rIL_v5 609 40 102 4376307 244956205 = (4804928, 296602449) := by decide +kernel
private theorem hPK_v5_4 : pluckerChunk 166 48 48 20 214 28 24 cML_v5 rIL_v5 609 40 62 4804928 296602449 = (4806758, 296887564) := by decide +kernel
private theorem hPK_v5_5 : pluckerChunk 166 48 48 20 214 28 24 cML_v5 rIL_v5 609 40 22 4806758 296887564 = (4806758, 296887564) := by decide +kernel
private theorem hPK_v5_6 : pluckerChunk 166 48 48 20 214 28 24 cML_v5 rIL_v5 609 22 0 4806758 296887564 = (4806758, 296887564) := by decide +kernel
private theorem hPK_v5 : pluckerUGFast 166 48 48 20 214 28 = (4806758, 296887564) := by
  apply pluckerUGFast_of_chunk hMF_v5 hsB_v5 hML_v5 hRL_v5
  rw [show 48 + 214 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_0]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_1]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_2]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_3]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_4]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_5]
  exact hPK_v5_6

theorem entry5_2031 : proved 2031 2340 sheet5 := by
  change skewCheck 2031 2340 25000000 20 ⟨121, 166, 48, 48, 20, 28, 411⟩ = true
  exact skewCheck_of_vals hTS_v5 hTR_v5 hPK_z5 hPK_v5 (by decide +kernel)

def sheet33 : Device := ⟨⟨87, 119, 36, 36, 13, 5, 125⟩, 8500000, 13⟩

private def cML_z33 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_z33 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327]
private theorem hMF_z33 : cFastB 36 36 13 155 36 36 = 336 := by decide +kernel
private theorem hsB_z33 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem hML_z33 : buildCMid 36 36 13 155 (nmin (119 + 1) 36) 0 = cML_z33 := by decide +kernel
private theorem hRL_z33 : buildRInf 13 336 200 1 = rIL_z33 := by decide +kernel
private theorem hPK_z33_0 : pluckerChunk 119 36 36 13 155 13 18 cML_z33 rIL_z33 336 40 151 0 0 = (500220, 8763981) := by decide +kernel
private theorem hPK_z33_1 : pluckerChunk 119 36 36 13 155 13 18 cML_z33 rIL_z33 336 40 111 500220 8763981 = (1311669, 40992455) := by decide +kernel
private theorem hPK_z33_2 : pluckerChunk 119 36 36 13 155 13 18 cML_z33 rIL_z33 336 40 71 1311669 40992455 = (1587950, 62022031) := by decide +kernel
private theorem hPK_z33_3 : pluckerChunk 119 36 36 13 155 13 18 cML_z33 rIL_z33 336 40 31 1587950 62022031 = (1590244, 62270748) := by decide +kernel
private theorem hPK_z33_4 : pluckerChunk 119 36 36 13 155 13 18 cML_z33 rIL_z33 336 31 0 1590244 62270748 = (1590244, 62270748) := by decide +kernel
private theorem hPK_z33 : pluckerUGFast 119 36 36 13 155 13 = (1590244, 62270748) := by
  apply pluckerUGFast_of_chunk hMF_z33 hsB_z33 hML_z33 hRL_z33
  rw [show 36 + 155 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_z33_0]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_z33_1]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_z33_2]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_z33_3]
  exact hPK_z33_4
private def cML_v33 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 258, 270, 281, 291, 300, 308, 315, 321, 326, 330, 333, 335]
private def rIL_v33 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335]
private theorem hMF_v33 : cFastB 36 36 13 155 36 36 = 336 := by decide +kernel
private theorem hsB_v33 : Nat.sqrt 336 = 18 := by decide +kernel
private theorem hML_v33 : buildCMid 36 36 13 155 (nmin (119 + 1) 36) 0 = cML_v33 := by decide +kernel
private theorem hRL_v33 : buildRInf 5 336 200 1 = rIL_v33 := by decide +kernel
private theorem hTS_v33 : triStatsFast 119 36 36 13 = (34272, 2336852, 771694) := by decide +kernel
private theorem hTR_v33_0 : triRankChunk 87 36 36 13 80 40 0 = 429853 := by decide +kernel
private theorem hTR_v33_1 : triRankChunk 87 36 36 13 40 0 429853 = 873065 := by decide +kernel
private theorem hTR_v33 : triRankFastB 87 119 36 36 13 = 873065 := by
  apply triRankFastB_of_chunk
  rw [show 119 + 1 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_v33_0]
  exact hTR_v33_1
private theorem hPK_v33_0 : pluckerChunk 119 36 36 13 155 5 18 cML_v33 rIL_v33 336 40 151 0 0 = (546106, 5145260) := by decide +kernel
private theorem hPK_v33_1 : pluckerChunk 119 36 36 13 155 5 18 cML_v33 rIL_v33 336 40 111 546106 5145260 = (1500814, 33133883) := by decide +kernel
private theorem hPK_v33_2 : pluckerChunk 119 36 36 13 155 5 18 cML_v33 rIL_v33 336 40 71 1500814 33133883 = (1921495, 61175762) := by decide +kernel
private theorem hPK_v33_3 : pluckerChunk 119 36 36 13 155 5 18 cML_v33 rIL_v33 336 40 31 1921495 61175762 = (1951382, 64086894) := by decide +kernel
private theorem hPK_v33_4 : pluckerChunk 119 36 36 13 155 5 18 cML_v33 rIL_v33 336 31 0 1951382 64086894 = (1951382, 64086894) := by decide +kernel
private theorem hPK_v33 : pluckerUGFast 119 36 36 13 155 5 = (1951382, 64086894) := by
  apply pluckerUGFast_of_chunk hMF_v33 hsB_v33 hML_v33 hRL_v33
  rw [show 36 + 155 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_v33_0]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_v33_1]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_v33_2]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_v33_3]
  exact hPK_v33_4

theorem entry33_2031 : proved 2031 2340 sheet33 := by
  change skewCheck 2031 2340 8500000 13 ⟨87, 119, 36, 36, 13, 5, 125⟩ = true
  exact skewCheck_of_vals hTS_v33 hTR_v33 hPK_z33 hPK_v33 (by decide +kernel)

def sheet61 : Device := ⟨⟨75, 102, 32, 32, 14, 10, 98⟩, 179, 2⟩

private def cML_z61 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_z61 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280]
private theorem hMF_z61 : cFastB 32 32 14 134 32 32 = 285 := by decide +kernel
private theorem hsB_z61 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem hML_z61 : buildCMid 32 32 14 134 (nmin (102 + 1) 32) 0 = cML_z61 := by decide +kernel
private theorem hRL_z61 : buildRInf 2 285 200 1 = rIL_z61 := by decide +kernel
private theorem hPK_z61_0 : pluckerChunk 102 32 32 14 134 2 16 cML_z61 rIL_z61 285 40 126 0 0 = (448567, 2952875) := by decide +kernel
private theorem hPK_z61_1 : pluckerChunk 102 32 32 14 134 2 16 cML_z61 rIL_z61 285 40 86 448567 2952875 = (1111862, 20625467) := by decide +kernel
private theorem hPK_z61_2 : pluckerChunk 102 32 32 14 134 2 16 cML_z61 rIL_z61 285 40 46 1111862 20625467 = (1328526, 34017434) := by decide +kernel
private theorem hPK_z61_3 : pluckerChunk 102 32 32 14 134 2 16 cML_z61 rIL_z61 285 40 6 1328526 34017434 = (1330661, 34213394) := by decide +kernel
private theorem hPK_z61_4 : pluckerChunk 102 32 32 14 134 2 16 cML_z61 rIL_z61 285 6 0 1330661 34213394 = (1330661, 34213394) := by decide +kernel
private theorem hPK_z61 : pluckerUGFast 102 32 32 14 134 2 = (1330661, 34213394) := by
  apply pluckerUGFast_of_chunk hMF_z61 hsB_z61 hML_z61 hRL_z61
  rw [show 32 + 134 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_z61_0]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_z61_1]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_z61_2]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_z61_3]
  exact hPK_z61_4
private def cML_v61 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_v61 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276]
private theorem hMF_v61 : cFastB 32 32 14 134 32 32 = 285 := by decide +kernel
private theorem hsB_v61 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem hML_v61 : buildCMid 32 32 14 134 (nmin (102 + 1) 32) 0 = cML_v61 := by decide +kernel
private theorem hRL_v61 : buildRInf 10 285 200 1 = rIL_v61 := by decide +kernel
private theorem hTS_v61 : triStatsFast 102 32 32 14 = (24795, 1455970, 507695) := by decide +kernel
private theorem hTR_v61_0 : triRankChunk 75 32 32 14 80 23 0 = 418639 := by decide +kernel
private theorem hTR_v61_1 : triRankChunk 75 32 32 14 23 0 418639 = 545544 := by decide +kernel
private theorem hTR_v61 : triRankFastB 75 102 32 32 14 = 545544 := by
  apply triRankFastB_of_chunk
  rw [show 102 + 1 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_v61_0]
  exact hTR_v61_1
private theorem hPK_v61_0 : pluckerChunk 102 32 32 14 134 10 16 cML_v61 rIL_v61 285 40 126 0 0 = (402241, 6072302) := by decide +kernel
private theorem hPK_v61_1 : pluckerChunk 102 32 32 14 134 10 16 cML_v61 rIL_v61 285 40 86 402241 6072302 = (921496, 26203034) := by decide +kernel
private theorem hPK_v61_2 : pluckerChunk 102 32 32 14 134 10 16 cML_v61 rIL_v61 285 40 46 921496 26203034 = (1018263, 33114941) := by decide +kernel
private theorem hPK_v61_3 : pluckerChunk 102 32 32 14 134 10 16 cML_v61 rIL_v61 285 40 6 1018263 33114941 = (1018263, 33114941) := by decide +kernel
private theorem hPK_v61_4 : pluckerChunk 102 32 32 14 134 10 16 cML_v61 rIL_v61 285 6 0 1018263 33114941 = (1018263, 33114941) := by decide +kernel
private theorem hPK_v61 : pluckerUGFast 102 32 32 14 134 10 = (1018263, 33114941) := by
  apply pluckerUGFast_of_chunk hMF_v61 hsB_v61 hML_v61 hRL_v61
  rw [show 32 + 134 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_v61_0]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_v61_1]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_v61_2]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_v61_3]
  exact hPK_v61_4

theorem entry61_2601 : proved 2601 2750 sheet61 := by
  change skewCheck 2601 2750 179 2 ⟨75, 102, 32, 32, 14, 10, 98⟩ = true
  exact skewCheck_of_vals hTS_v61 hTR_v61 hPK_z61 hPK_v61 (by decide +kernel)

def sheet89 : Device := ⟨⟨64, 88, 25, 25, 8, 4, 166⟩, 8500000, 8⟩

private def cML_z89 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 126, 134, 141, 147, 152, 156, 159, 161]
private def rIL_z89 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148]
private theorem hMF_z89 : cFastB 25 25 8 113 25 25 = 162 := by decide +kernel
private theorem hsB_z89 : Nat.sqrt 162 = 12 := by decide +kernel
private theorem hML_z89 : buildCMid 25 25 8 113 (nmin (88 + 1) 25) 0 = cML_z89 := by decide +kernel
private theorem hRL_z89 : buildRInf 8 162 200 1 = rIL_z89 := by decide +kernel
private theorem hPK_z89_0 : pluckerChunk 88 25 25 8 113 8 12 cML_z89 rIL_z89 162 40 98 0 0 = (243490, 3763163) := by decide +kernel
private theorem hPK_z89_1 : pluckerChunk 88 25 25 8 113 8 12 cML_z89 rIL_z89 162 40 58 243490 3763163 = (438490, 12011142) := by decide +kernel
private theorem hPK_z89_2 : pluckerChunk 88 25 25 8 113 8 12 cML_z89 rIL_z89 162 40 18 438490 12011142 = (447884, 12688439) := by decide +kernel
private theorem hPK_z89_3 : pluckerChunk 88 25 25 8 113 8 12 cML_z89 rIL_z89 162 18 0 447884 12688439 = (447884, 12688439) := by decide +kernel
private theorem hPK_z89 : pluckerUGFast 88 25 25 8 113 8 = (447884, 12688439) := by
  apply pluckerUGFast_of_chunk hMF_z89 hsB_z89 hML_z89 hRL_z89
  rw [show 25 + 113 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_z89_0]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_z89_1]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_z89_2]
  exact hPK_z89_3
private def cML_v89 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 126, 134, 141, 147, 152, 156, 159, 161]
private def rIL_v89 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152]
private theorem hMF_v89 : cFastB 25 25 8 113 25 25 = 162 := by decide +kernel
private theorem hsB_v89 : Nat.sqrt 162 = 12 := by decide +kernel
private theorem hML_v89 : buildCMid 25 25 8 113 (nmin (88 + 1) 25) 0 = cML_v89 := by decide +kernel
private theorem hRL_v89 : buildRInf 4 162 200 1 = rIL_v89 := by decide +kernel
private theorem hTS_v89 : triStatsFast 88 25 25 8 = (12393, 620028, 189864) := by decide +kernel
private theorem hTR_v89_0 : triRankChunk 64 25 25 8 80 9 0 = 224655 := by decide +kernel
private theorem hTR_v89_1 : triRankChunk 64 25 25 8 9 0 224655 = 234225 := by decide +kernel
private theorem hTR_v89 : triRankFastB 64 88 25 25 8 = 234225 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_v89_0]
  exact hTR_v89_1
private theorem hPK_v89_0 : pluckerChunk 88 25 25 8 113 4 12 cML_v89 rIL_v89 162 40 98 0 0 = (261578, 2865330) := by decide +kernel
private theorem hPK_v89_1 : pluckerChunk 88 25 25 8 113 4 12 cML_v89 rIL_v89 162 40 58 261578 2865330 = (491818, 11469550) := by decide +kernel
private theorem hPK_v89_2 : pluckerChunk 88 25 25 8 113 4 12 cML_v89 rIL_v89 162 40 18 491818 11469550 = (513162, 12913310) := by decide +kernel
private theorem hPK_v89_3 : pluckerChunk 88 25 25 8 113 4 12 cML_v89 rIL_v89 162 18 0 513162 12913310 = (513162, 12913310) := by decide +kernel
private theorem hPK_v89 : pluckerUGFast 88 25 25 8 113 4 = (513162, 12913310) := by
  apply pluckerUGFast_of_chunk hMF_v89 hsB_v89 hML_v89 hRL_v89
  rw [show 25 + 113 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_v89_0]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_v89_1]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_v89_2]
  exact hPK_v89_3

theorem entry89_2601 : proved 2601 2750 sheet89 := by
  change skewCheck 2601 2750 8500000 8 ⟨64, 88, 25, 25, 8, 4, 166⟩ = true
  exact skewCheck_of_vals hTS_v89 hTR_v89 hPK_z89 hPK_v89 (by decide +kernel)

def sheet117 : Device := ⟨⟨56, 77, 22, 22, 9, 15, 141⟩, 229, 0⟩

private def cML_z117 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_z117 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132]
private theorem hMF_z117 : cFastB 22 22 9 99 22 22 = 140 := by decide +kernel
private theorem hsB_z117 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem hML_z117 : buildCMid 22 22 9 99 (nmin (77 + 1) 22) 0 = cML_z117 := by decide +kernel
private theorem hRL_z117 : buildRInf 0 140 200 1 = rIL_z117 := by decide +kernel
private theorem hPK_z117_0 : pluckerChunk 77 22 22 9 99 0 11 cML_z117 rIL_z117 140 40 81 0 0 = (220837, 1377794) := by decide +kernel
private theorem hPK_z117_1 : pluckerChunk 77 22 22 9 99 0 11 cML_z117 rIL_z117 140 40 41 220837 1377794 = (398910, 6881711) := by decide +kernel
private theorem hPK_z117_2 : pluckerChunk 77 22 22 9 99 0 11 cML_z117 rIL_z117 140 40 1 398910 6881711 = (410810, 7596788) := by decide +kernel
private theorem hPK_z117_3 : pluckerChunk 77 22 22 9 99 0 11 cML_z117 rIL_z117 140 1 0 410810 7596788 = (410810, 7596788) := by decide +kernel
private theorem hPK_z117 : pluckerUGFast 77 22 22 9 99 0 = (410810, 7596788) := by
  apply pluckerUGFast_of_chunk hMF_z117 hsB_z117 hML_z117 hRL_z117
  rw [show 22 + 99 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_z117_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_z117_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_z117_2]
  exact hPK_z117_3
private def cML_v117 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_v117 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127]
private theorem hMF_v117 : cFastB 22 22 9 99 22 22 = 140 := by decide +kernel
private theorem hsB_v117 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem hML_v117 : buildCMid 22 22 9 99 (nmin (77 + 1) 22) 0 = cML_v117 := by decide +kernel
private theorem hRL_v117 : buildRInf 15 140 200 1 = rIL_v117 := by decide +kernel
private theorem hTS_v117 : triStatsFast 77 22 22 9 = (9380, 411005, 130905) := by decide +kernel
private theorem hTR_v117_0 : triRankChunk 56 22 22 9 78 0 0 = 154960 := by decide +kernel
private theorem hTR_v117 : triRankFastB 56 77 22 22 9 = 154960 := by
  apply triRankFastB_of_chunk
  exact hTR_v117_0
private theorem hPK_v117_0 : pluckerChunk 77 22 22 9 99 15 11 cML_v117 rIL_v117 140 40 81 0 0 = (157705, 3660799) := by decide +kernel
private theorem hPK_v117_1 : pluckerChunk 77 22 22 9 99 15 11 cML_v117 rIL_v117 140 40 41 157705 3660799 = (226130, 6870891) := by decide +kernel
private theorem hPK_v117_2 : pluckerChunk 77 22 22 9 99 15 11 cML_v117 rIL_v117 140 40 1 226130 6870891 = (226130, 6870891) := by decide +kernel
private theorem hPK_v117_3 : pluckerChunk 77 22 22 9 99 15 11 cML_v117 rIL_v117 140 1 0 226130 6870891 = (226130, 6870891) := by decide +kernel
private theorem hPK_v117 : pluckerUGFast 77 22 22 9 99 15 = (226130, 6870891) := by
  apply pluckerUGFast_of_chunk hMF_v117 hsB_v117 hML_v117 hRL_v117
  rw [show 22 + 99 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_v117_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_v117_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_v117_2]
  exact hPK_v117_3

theorem entry117_3201 : proved 3201 3429 sheet117 := by
  change skewCheck 3201 3429 229 0 ⟨56, 77, 22, 22, 9, 15, 141⟩ = true
  exact skewCheck_of_vals hTS_v117 hTR_v117 hPK_z117 hPK_v117 (by decide +kernel)

def sheet145 : Device := ⟨⟨48, 66, 18, 18, 6, 2, 128⟩, 8500000, 6⟩

private def cML_z145 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_z145 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81]
private theorem hMF_z145 : cFastB 18 18 6 84 18 18 = 91 := by decide +kernel
private theorem hsB_z145 : Nat.sqrt 91 = 9 := by decide +kernel
private theorem hML_z145 : buildCMid 18 18 6 84 (nmin (66 + 1) 18) 0 = cML_z145 := by decide +kernel
private theorem hRL_z145 : buildRInf 6 91 200 1 = rIL_z145 := by decide +kernel
private theorem hPK_z145_0 : pluckerChunk 66 18 18 6 84 6 9 cML_z145 rIL_z145 91 40 62 0 0 = (108707, 1693481) := by decide +kernel
private theorem hPK_z145_1 : pluckerChunk 66 18 18 6 84 6 9 cML_z145 rIL_z145 91 40 22 108707 1693481 = (143552, 3093699) := by decide +kernel
private theorem hPK_z145_2 : pluckerChunk 66 18 18 6 84 6 9 cML_z145 rIL_z145 91 22 0 143552 3093699 = (143552, 3093699) := by decide +kernel
private theorem hPK_z145 : pluckerUGFast 66 18 18 6 84 6 = (143552, 3093699) := by
  apply pluckerUGFast_of_chunk hMF_z145 hsB_z145 hML_z145 hRL_z145
  rw [show 18 + 84 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_z145_0]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_z145_1]
  exact hPK_z145_2
private def cML_v145 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_v145 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem hMF_v145 : cFastB 18 18 6 84 18 18 = 91 := by decide +kernel
private theorem hsB_v145 : Nat.sqrt 91 = 9 := by decide +kernel
private theorem hML_v145 : buildCMid 18 18 6 84 (nmin (66 + 1) 18) 0 = cML_v145 := by decide +kernel
private theorem hRL_v145 : buildRInf 2 91 200 1 = rIL_v145 := by decide +kernel
private theorem hTS_v145 : triStatsFast 66 18 18 6 = (5278, 197106, 58450) := by decide +kernel
private theorem hTR_v145_0 : triRankChunk 48 18 18 6 67 0 0 = 75607 := by decide +kernel
private theorem hTR_v145 : triRankFastB 48 66 18 18 6 = 75607 := by
  apply triRankFastB_of_chunk
  exact hTR_v145_0
private theorem hPK_v145_0 : pluckerChunk 66 18 18 6 84 2 9 cML_v145 rIL_v145 91 40 62 0 0 = (121931, 1317685) := by decide +kernel
private theorem hPK_v145_1 : pluckerChunk 66 18 18 6 84 2 9 cML_v145 rIL_v145 91 40 22 121931 1317685 = (172922, 3163994) := by decide +kernel
private theorem hPK_v145_2 : pluckerChunk 66 18 18 6 84 2 9 cML_v145 rIL_v145 91 22 0 172922 3163994 = (172922, 3163994) := by decide +kernel
private theorem hPK_v145 : pluckerUGFast 66 18 18 6 84 2 = (172922, 3163994) := by
  apply pluckerUGFast_of_chunk hMF_v145 hsB_v145 hML_v145 hRL_v145
  rw [show 18 + 84 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_v145_0]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_v145_1]
  exact hPK_v145_2

theorem entry145_3201 : proved 3201 3429 sheet145 := by
  change skewCheck 3201 3429 8500000 6 ⟨48, 66, 18, 18, 6, 2, 128⟩ = true
  exact skewCheck_of_vals hTS_v145 hTR_v145 hPK_z145 hPK_v145 (by decide +kernel)

def sheet173 : Device := ⟨⟨41, 56, 16, 16, 6, 1, 89⟩, 119, 1⟩

private def cML_z173 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_z173 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_z173 : cFastB 16 16 6 72 16 16 = 77 := by decide +kernel
private theorem hsB_z173 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem hML_z173 : buildCMid 16 16 6 72 (nmin (56 + 1) 16) 0 = cML_z173 := by decide +kernel
private theorem hRL_z173 : buildRInf 1 77 200 1 = rIL_z173 := by decide +kernel
private theorem hPK_z173_0 : pluckerChunk 56 16 16 6 72 1 8 cML_z173 rIL_z173 77 40 48 0 0 = (87662, 861050) := by decide +kernel
private theorem hPK_z173_1 : pluckerChunk 56 16 16 6 72 1 8 cML_z173 rIL_z173 77 40 8 87662 861050 = (110986, 1634177) := by decide +kernel
private theorem hPK_z173_2 : pluckerChunk 56 16 16 6 72 1 8 cML_z173 rIL_z173 77 8 0 110986 1634177 = (110986, 1634177) := by decide +kernel
private theorem hPK_z173 : pluckerUGFast 56 16 16 6 72 1 = (110986, 1634177) := by
  apply pluckerUGFast_of_chunk hMF_z173 hsB_z173 hML_z173 hRL_z173
  rw [show 16 + 72 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_z173_0]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_z173_1]
  exact hPK_z173_2
private def cML_v173 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_v173 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_v173 : cFastB 16 16 6 72 16 16 = 77 := by decide +kernel
private theorem hsB_v173 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem hML_v173 : buildCMid 16 16 6 72 (nmin (56 + 1) 16) 0 = cML_v173 := by decide +kernel
private theorem hRL_v173 : buildRInf 1 77 200 1 = rIL_v173 := by decide +kernel
private theorem hTS_v173 : triStatsFast 56 16 16 6 = (3773, 120197, 37681) := by decide +kernel
private theorem hTR_v173_0 : triRankChunk 41 16 16 6 57 0 0 = 46312 := by decide +kernel
private theorem hTR_v173 : triRankFastB 41 56 16 16 6 = 46312 := by
  apply triRankFastB_of_chunk
  exact hTR_v173_0
private theorem hPK_v173_0 : pluckerChunk 56 16 16 6 72 1 8 cML_v173 rIL_v173 77 40 48 0 0 = (87662, 861050) := by decide +kernel
private theorem hPK_v173_1 : pluckerChunk 56 16 16 6 72 1 8 cML_v173 rIL_v173 77 40 8 87662 861050 = (110986, 1634177) := by decide +kernel
private theorem hPK_v173_2 : pluckerChunk 56 16 16 6 72 1 8 cML_v173 rIL_v173 77 8 0 110986 1634177 = (110986, 1634177) := by decide +kernel
private theorem hPK_v173 : pluckerUGFast 56 16 16 6 72 1 = (110986, 1634177) := by
  apply pluckerUGFast_of_chunk hMF_v173 hsB_v173 hML_v173 hRL_v173
  rw [show 16 + 72 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_v173_0]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_v173_1]
  exact hPK_v173_2

theorem entry173_2901 : proved 2901 3200 sheet173 := by
  change skewCheck 2901 3200 119 1 ⟨41, 56, 16, 16, 6, 1, 89⟩ = true
  exact skewCheck_of_vals hTS_v173 hTR_v173 hPK_z173 hPK_v173 (by decide +kernel)

def sheet201 : Device := ⟨⟨35, 48, 14, 14, 6, 1, 91⟩, 319, 0⟩

private def cML_z201 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_z201 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem hMF_z201 : cFastB 14 14 6 62 14 14 = 63 := by decide +kernel
private theorem hsB_z201 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_z201 : buildCMid 14 14 6 62 (nmin (48 + 1) 14) 0 = cML_z201 := by decide +kernel
private theorem hRL_z201 : buildRInf 0 63 200 1 = rIL_z201 := by decide +kernel
private theorem hPK_z201_0 : pluckerChunk 48 14 14 6 62 0 7 cML_z201 rIL_z201 63 40 36 0 0 = (62230, 537177) := by decide +kernel
private theorem hPK_z201_1 : pluckerChunk 48 14 14 6 62 0 7 cML_z201 rIL_z201 63 36 0 62230 537177 = (72429, 849039) := by decide +kernel
private theorem hPK_z201 : pluckerUGFast 48 14 14 6 62 0 = (72429, 849039) := by
  apply pluckerUGFast_of_chunk hMF_z201 hsB_z201 hML_z201 hRL_z201
  rw [show 14 + 62 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_z201_0]
  exact hPK_z201_1
private def cML_v201 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_v201 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_v201 : cFastB 14 14 6 62 14 14 = 63 := by decide +kernel
private theorem hsB_v201 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_v201 : buildCMid 14 14 6 62 (nmin (48 + 1) 14) 0 = cML_v201 := by decide +kernel
private theorem hRL_v201 : buildRInf 1 63 200 1 = rIL_v201 := by decide +kernel
private theorem hTS_v201 : triStatsFast 48 14 14 6 = (2646, 72429, 23436) := by decide +kernel
private theorem hTR_v201_0 : triRankChunk 35 14 14 6 49 0 0 = 27566 := by decide +kernel
private theorem hTR_v201 : triRankFastB 35 48 14 14 6 = 27566 := by
  apply triRankFastB_of_chunk
  exact hTR_v201_0
private theorem hPK_v201_0 : pluckerChunk 48 14 14 6 62 1 7 cML_v201 rIL_v201 63 40 36 0 0 = (58538, 596779) := by decide +kernel
private theorem hPK_v201_1 : pluckerChunk 48 14 14 6 62 1 7 cML_v201 rIL_v201 63 36 0 58538 596779 = (66238, 844996) := by decide +kernel
private theorem hPK_v201 : pluckerUGFast 48 14 14 6 62 1 = (66238, 844996) := by
  apply pluckerUGFast_of_chunk hMF_v201 hsB_v201 hML_v201 hRL_v201
  rw [show 14 + 62 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_v201_0]
  exact hPK_v201_1

theorem entry201_2601 : proved 2601 2750 sheet201 := by
  change skewCheck 2601 2750 319 0 ⟨35, 48, 14, 14, 6, 1, 91⟩ = true
  exact skewCheck_of_vals hTS_v201 hTR_v201 hPK_z201 hPK_v201 (by decide +kernel)

def sheet229 : Device := ⟨⟨27, 37, 9, 9, 3, 0, 273⟩, 319, 0⟩

private def cML_z229 : List ℕ := [1, 3, 6, 10, 14, 18, 22, 25, 27]
private def rIL_z229 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25]
private theorem hMF_z229 : cFastB 9 9 3 46 9 9 = 28 := by decide +kernel
private theorem hsB_z229 : Nat.sqrt 28 = 5 := by decide +kernel
private theorem hML_z229 : buildCMid 9 9 3 46 (nmin (37 + 1) 9) 0 = cML_z229 := by decide +kernel
private theorem hRL_z229 : buildRInf 0 28 200 1 = rIL_z229 := by decide +kernel
private theorem hPK_z229_0 : pluckerChunk 37 9 9 3 46 0 5 cML_z229 rIL_z229 28 40 15 0 0 = (19144, 180588) := by decide +kernel
private theorem hPK_z229_1 : pluckerChunk 37 9 9 3 46 0 5 cML_z229 rIL_z229 28 15 0 19144 180588 = (19358, 187447) := by decide +kernel
private theorem hPK_z229 : pluckerUGFast 37 9 9 3 46 0 = (19358, 187447) := by
  apply pluckerUGFast_of_chunk hMF_z229 hsB_z229 hML_z229 hRL_z229
  rw [show 9 + 46 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_z229_0]
  exact hPK_z229_1
private def cML_v229 : List ℕ := [1, 3, 6, 10, 14, 18, 22, 25, 27]
private def rIL_v229 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25]
private theorem hMF_v229 : cFastB 9 9 3 46 9 9 = 28 := by decide +kernel
private theorem hsB_v229 : Nat.sqrt 28 = 5 := by decide +kernel
private theorem hML_v229 : buildCMid 9 9 3 46 (nmin (37 + 1) 9) 0 = cML_v229 := by decide +kernel
private theorem hRL_v229 : buildRInf 0 28 200 1 = rIL_v229 := by decide +kernel
private theorem hTS_v229 : triStatsFast 37 9 9 3 = (938, 19390, 5146) := by decide +kernel
private theorem hTR_v229_0 : triRankChunk 27 9 9 3 38 0 0 = 7820 := by decide +kernel
private theorem hTR_v229 : triRankFastB 27 37 9 9 3 = 7820 := by
  apply triRankFastB_of_chunk
  exact hTR_v229_0
private theorem hPK_v229_0 : pluckerChunk 37 9 9 3 46 0 5 cML_v229 rIL_v229 28 40 15 0 0 = (19144, 180588) := by decide +kernel
private theorem hPK_v229_1 : pluckerChunk 37 9 9 3 46 0 5 cML_v229 rIL_v229 28 15 0 19144 180588 = (19358, 187447) := by decide +kernel
private theorem hPK_v229 : pluckerUGFast 37 9 9 3 46 0 = (19358, 187447) := by
  apply pluckerUGFast_of_chunk hMF_v229 hsB_v229 hML_v229 hRL_v229
  rw [show 9 + 46 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_v229_0]
  exact hPK_v229_1

theorem entry229_3201 : proved 3201 3429 sheet229 := by
  change skewCheck 3201 3429 319 0 ⟨27, 37, 9, 9, 3, 0, 273⟩ = true
  exact skewCheck_of_vals hTS_v229 hTR_v229 hPK_z229 hPK_v229 (by decide +kernel)


end Koala7039.Projection.Cases
