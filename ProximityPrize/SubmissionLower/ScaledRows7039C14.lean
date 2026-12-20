import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet14 : Device := ⟨⟨144, 197, 59, 59, 24, 83, 466⟩, 499, 3⟩

private def cML_z14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 550, 575, 600, 624, 647, 669, 690, 710, 729, 747, 764, 780, 795, 809, 822, 834, 845, 855, 864, 872, 879, 885, 890, 894, 897, 899]
private def rIL_z14 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882]
private theorem hMF_z14 : cFastB 59 59 24 256 59 59 = 900 := by decide +kernel
private theorem hsB_z14 : Nat.sqrt 900 = 30 := by decide +kernel
private theorem hML_z14 : buildCMid 59 59 24 256 (nmin (197 + 1) 59) 0 = cML_z14 := by decide +kernel
private theorem hRL_z14 : buildRInf 3 900 200 1 = rIL_z14 := by decide +kernel
private theorem hPK_z14_0 : pluckerChunk 197 59 59 24 256 3 30 cML_z14 rIL_z14 900 40 275 0 0 = (1049951, 7360603) := by decide +kernel
private theorem hPK_z14_1 : pluckerChunk 197 59 59 24 256 3 30 cML_z14 rIL_z14 900 40 235 1049951 7360603 = (5956515, 73706443) := by decide +kernel
private theorem hPK_z14_2 : pluckerChunk 197 59 59 24 256 3 30 cML_z14 rIL_z14 900 40 195 5956515 73706443 = (10549173, 257168676) := by decide +kernel
private theorem hPK_z14_3 : pluckerChunk 197 59 59 24 256 3 30 cML_z14 rIL_z14 900 40 155 10549173 257168676 = (13720733, 506941356) := by decide +kernel
private theorem hPK_z14_4 : pluckerChunk 197 59 59 24 256 3 30 cML_z14 rIL_z14 900 40 115 13720733 506941356 = (15452373, 710210036) := by decide +kernel
private theorem hPK_z14_5 : pluckerChunk 197 59 59 24 256 3 30 cML_z14 rIL_z14 900 40 75 15452373 710210036 = (15887943, 776601957) := by decide +kernel
private theorem hPK_z14_6 : pluckerChunk 197 59 59 24 256 3 30 cML_z14 rIL_z14 900 40 35 15887943 776601957 = (15890081, 777000731) := by decide +kernel
private theorem hPK_z14_7 : pluckerChunk 197 59 59 24 256 3 30 cML_z14 rIL_z14 900 35 0 15890081 777000731 = (15890081, 777000731) := by decide +kernel
private theorem hPK_z14 : pluckerUGFast 197 59 59 24 256 3 = (15890081, 777000731) := by
  apply pluckerUGFast_of_chunk hMF_z14 hsB_z14 hML_z14 hRL_z14
  rw [show 59 + 256 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_z14_0]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_z14_1]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_z14_2]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_z14_3]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_z14_4]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_z14_5]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_z14_6]
  exact hPK_z14_7
private def cML_v14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 550, 575, 600, 624, 647, 669, 690, 710, 729, 747, 764, 780, 795, 809, 822, 834, 845, 855, 864, 872, 879, 885, 890, 894, 897, 899]
private def rIL_v14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem hMF_v14 : cFastB 59 59 24 256 59 59 = 900 := by decide +kernel
private theorem hsB_v14 : Nat.sqrt 900 = 30 := by decide +kernel
private theorem hML_v14 : buildCMid 59 59 24 256 (nmin (197 + 1) 59) 0 = cML_v14 := by decide +kernel
private theorem hRL_v14 : buildRInf 83 900 200 1 = rIL_v14 := by decide +kernel
private theorem hTS_v14 : triStatsFast 197 59 59 24 = (151650, 17102400, 5711450) := by decide +kernel
private theorem hTR_v14_0 : triRankChunk 144 59 59 24 80 118 0 = 645322 := by decide +kernel
private theorem hTR_v14_1 : triRankChunk 144 59 59 24 80 38 645322 = 5273940 := by decide +kernel
private theorem hTR_v14_2 : triRankChunk 144 59 59 24 38 0 5273940 = 6372011 := by decide +kernel
private theorem hTR_v14 : triRankFastB 144 197 59 59 24 = 6372011 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_v14_0]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_v14_1]
  exact hTR_v14_2
private theorem hPK_v14_0 : pluckerChunk 197 59 59 24 256 83 30 cML_v14 rIL_v14 900 40 275 0 0 = (573951, 49957563) := by decide +kernel
private theorem hPK_v14_1 : pluckerChunk 197 59 59 24 256 83 30 cML_v14 rIL_v14 900 40 235 573951 49957563 = (2887500, 272009517) := by decide +kernel
private theorem hPK_v14_2 : pluckerChunk 197 59 59 24 256 83 30 cML_v14 rIL_v14 900 40 195 2887500 272009517 = (4222861, 444362479) := by decide +kernel
private theorem hPK_v14_3 : pluckerChunk 197 59 59 24 256 83 30 cML_v14 rIL_v14 900 40 155 4222861 444362479 = (4384197, 470670898) := by decide +kernel
private theorem hPK_v14_4 : pluckerChunk 197 59 59 24 256 83 30 cML_v14 rIL_v14 900 40 115 4384197 470670898 = (4384197, 470670898) := by decide +kernel
private theorem hPK_v14_5 : pluckerChunk 197 59 59 24 256 83 30 cML_v14 rIL_v14 900 40 75 4384197 470670898 = (4384197, 470670898) := by decide +kernel
private theorem hPK_v14_6 : pluckerChunk 197 59 59 24 256 83 30 cML_v14 rIL_v14 900 40 35 4384197 470670898 = (4384197, 470670898) := by decide +kernel
private theorem hPK_v14_7 : pluckerChunk 197 59 59 24 256 83 30 cML_v14 rIL_v14 900 35 0 4384197 470670898 = (4384197, 470670898) := by decide +kernel
private theorem hPK_v14 : pluckerUGFast 197 59 59 24 256 83 = (4384197, 470670898) := by
  apply pluckerUGFast_of_chunk hMF_v14 hsB_v14 hML_v14 hRL_v14
  rw [show 59 + 256 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_v14_0]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_v14_1]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_v14_2]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_v14_3]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_v14_4]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_v14_5]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_v14_6]
  exact hPK_v14_7

theorem entry14_2901 : proved 2901 3349 sheet14 := by
  change skewCheck 2901 3349 499 3 ⟨144, 197, 59, 59, 24, 83, 466⟩ = true
  exact skewCheck_of_vals hTS_v14 hTR_v14 hPK_z14 hPK_v14 (by decide +kernel)


theorem entry14_3001 : proved 3001 3349 sheet14 := by
  change skewCheck 3001 3349 499 3 ⟨144, 197, 59, 59, 24, 83, 466⟩ = true
  exact skewCheck_of_vals hTS_v14 hTR_v14 hPK_z14 hPK_v14 (by decide +kernel)


theorem entry14_3201 : proved 3201 3349 sheet14 := by
  change skewCheck 3201 3349 499 3 ⟨144, 197, 59, 59, 24, 83, 466⟩ = true
  exact skewCheck_of_vals hTS_v14 hTR_v14 hPK_z14 hPK_v14 (by decide +kernel)

def sheet30 : Device := ⟨⟨101, 138, 41, 41, 17, 17, 125⟩, 25000, 13⟩

private def cML_z30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_z30 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429]
private theorem hMF_z30 : cFastB 41 41 17 179 41 41 = 450 := by decide +kernel
private theorem hsB_z30 : Nat.sqrt 450 = 21 := by decide +kernel
private theorem hML_z30 : buildCMid 41 41 17 179 (nmin (138 + 1) 41) 0 = cML_z30 := by decide +kernel
private theorem hRL_z30 : buildRInf 13 450 200 1 = rIL_z30 := by decide +kernel
private theorem hPK_z30_0 : pluckerChunk 138 41 41 17 179 13 21 cML_z30 rIL_z30 450 40 180 0 0 = (637943, 10879845) := by decide +kernel
private theorem hPK_z30_1 : pluckerChunk 138 41 41 17 179 13 21 cML_z30 rIL_z30 450 40 140 637943 10879845 = (2110156, 62826743) := by decide +kernel
private theorem hPK_z30_2 : pluckerChunk 138 41 41 17 179 13 21 cML_z30 rIL_z30 450 40 100 2110156 62826743 = (2865556, 118581243) := by decide +kernel
private theorem hPK_z30_3 : pluckerChunk 138 41 41 17 179 13 21 cML_z30 rIL_z30 450 40 60 2865556 118581243 = (2983326, 131122458) := by decide +kernel
private theorem hPK_z30_4 : pluckerChunk 138 41 41 17 179 13 21 cML_z30 rIL_z30 450 40 20 2983326 131122458 = (2983326, 131122458) := by decide +kernel
private theorem hPK_z30_5 : pluckerChunk 138 41 41 17 179 13 21 cML_z30 rIL_z30 450 20 0 2983326 131122458 = (2983326, 131122458) := by decide +kernel
private theorem hPK_z30 : pluckerUGFast 138 41 41 17 179 13 = (2983326, 131122458) := by
  apply pluckerUGFast_of_chunk hMF_z30 hsB_z30 hML_z30 hRL_z30
  rw [show 41 + 179 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_z30_0]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_z30_1]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_z30_2]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_z30_3]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_z30_4]
  exact hPK_z30_5
private def cML_v30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_v30 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441]
private theorem hMF_v30 : cFastB 41 41 17 179 41 41 = 450 := by decide +kernel
private theorem hsB_v30 : Nat.sqrt 450 = 21 := by decide +kernel
private theorem hML_v30 : buildCMid 41 41 17 179 (nmin (138 + 1) 41) 0 = cML_v30 := by decide +kernel
private theorem hRL_v30 : buildRInf 17 450 200 1 = rIL_v30 := by decide +kernel
private theorem hTS_v30 : triStatsFast 138 41 41 17 = (53325, 4208250, 1396086) := by decide +kernel
private theorem hTR_v30_0 : triRankChunk 101 41 41 17 80 59 0 = 492869 := by decide +kernel
private theorem hTR_v30_1 : triRankChunk 101 41 41 17 59 0 492869 = 1580444 := by decide +kernel
private theorem hTR_v30 : triRankFastB 101 138 41 41 17 = 1580444 := by
  apply triRankFastB_of_chunk
  rw [show 138 + 1 = 80 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_v30_0]
  exact hTR_v30_1
private theorem hPK_v30_0 : pluckerChunk 138 41 41 17 179 17 21 cML_v30 rIL_v30 450 40 180 0 0 = (614195, 12933073) := by decide +kernel
private theorem hPK_v30_1 : pluckerChunk 138 41 41 17 179 17 21 cML_v30 rIL_v30 450 40 140 614195 12933073 = (2006727, 68135018) := by decide +kernel
private theorem hPK_v30_2 : pluckerChunk 138 41 41 17 179 17 21 cML_v30 rIL_v30 450 40 100 2006727 68135018 = (2681207, 120777792) := by decide +kernel
private theorem hPK_v30_3 : pluckerChunk 138 41 41 17 179 17 21 cML_v30 rIL_v30 450 40 60 2681207 120777792 = (2757807, 129210517) := by decide +kernel
private theorem hPK_v30_4 : pluckerChunk 138 41 41 17 179 17 21 cML_v30 rIL_v30 450 40 20 2757807 129210517 = (2757807, 129210517) := by decide +kernel
private theorem hPK_v30_5 : pluckerChunk 138 41 41 17 179 17 21 cML_v30 rIL_v30 450 20 0 2757807 129210517 = (2757807, 129210517) := by decide +kernel
private theorem hPK_v30 : pluckerUGFast 138 41 41 17 179 17 = (2757807, 129210517) := by
  apply pluckerUGFast_of_chunk hMF_v30 hsB_v30 hML_v30 hRL_v30
  rw [show 41 + 179 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_v30_0]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_v30_1]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_v30_2]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_v30_3]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_v30_4]
  exact hPK_v30_5

theorem entry30_3001 : proved 3001 3349 sheet30 := by
  change skewCheck 3001 3349 25000 13 ⟨101, 138, 41, 41, 17, 17, 125⟩ = true
  exact skewCheck_of_vals hTS_v30 hTR_v30 hPK_z30 hPK_v30 (by decide +kernel)


theorem entry30_3201 : proved 3201 3349 sheet30 := by
  change skewCheck 3201 3349 25000 13 ⟨101, 138, 41, 41, 17, 17, 125⟩ = true
  exact skewCheck_of_vals hTS_v30 hTR_v30 hPK_z30 hPK_v30 (by decide +kernel)

def sheet46 : Device := ⟨⟨83, 114, 31, 31, 12, 21, 329⟩, 8500000, 10⟩

private def cML_z46 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_z46 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255]
private theorem hMF_z46 : cFastB 31 31 12 145 31 31 = 260 := by decide +kernel
private theorem hsB_z46 : Nat.sqrt 260 = 16 := by decide +kernel
private theorem hML_z46 : buildCMid 31 31 12 145 (nmin (114 + 1) 31) 0 = cML_z46 := by decide +kernel
private theorem hRL_z46 : buildRInf 10 260 200 1 = rIL_z46 := by decide +kernel
private theorem hPK_z46_0 : pluckerChunk 114 31 31 12 145 10 16 cML_z46 rIL_z46 260 40 136 0 0 = (446669, 6909658) := by decide +kernel
private theorem hPK_z46_1 : pluckerChunk 114 31 31 12 145 10 16 cML_z46 rIL_z46 260 40 96 446669 6909658 = (1037869, 30863858) := by decide +kernel
private theorem hPK_z46_2 : pluckerChunk 114 31 31 12 145 10 16 cML_z46 rIL_z46 260 40 56 1037869 30863858 = (1217130, 44473382) := by decide +kernel
private theorem hPK_z46_3 : pluckerChunk 114 31 31 12 145 10 16 cML_z46 rIL_z46 260 40 16 1217130 44473382 = (1217379, 44500422) := by decide +kernel
private theorem hPK_z46_4 : pluckerChunk 114 31 31 12 145 10 16 cML_z46 rIL_z46 260 16 0 1217379 44500422 = (1217379, 44500422) := by decide +kernel
private theorem hPK_z46 : pluckerUGFast 114 31 31 12 145 10 = (1217379, 44500422) := by
  apply pluckerUGFast_of_chunk hMF_z46 hsB_z46 hML_z46 hRL_z46
  rw [show 31 + 145 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_z46_0]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_z46_1]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_z46_2]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_z46_3]
  exact hPK_z46_4
private def cML_v46 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_v46 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243]
private theorem hMF_v46 : cFastB 31 31 12 145 31 31 = 260 := by decide +kernel
private theorem hsB_v46 : Nat.sqrt 260 = 16 := by decide +kernel
private theorem hML_v46 : buildCMid 31 31 12 145 (nmin (114 + 1) 31) 0 = cML_v46 := by decide +kernel
private theorem hRL_v46 : buildRInf 21 260 200 1 = rIL_v46 := by decide +kernel
private theorem hTS_v46 : triStatsFast 114 31 31 12 = (25870, 1668940, 507702) := by decide +kernel
private theorem hTR_v46_0 : triRankChunk 83 31 31 12 80 35 0 = 335244 := by decide +kernel
private theorem hTR_v46_1 : triRankChunk 83 31 31 12 35 0 335244 = 636714 := by decide +kernel
private theorem hTR_v46 : triRankFastB 83 114 31 31 12 = 636714 := by
  apply triRankFastB_of_chunk
  rw [show 114 + 1 = 80 + 35 by decide, triRankChunk_add, Nat.zero_add, hTR_v46_0]
  exact hTR_v46_1
private theorem hPK_v46_0 : pluckerChunk 114 31 31 12 145 21 16 cML_v46 rIL_v46 260 40 136 0 0 = (389065, 10341680) := by decide +kernel
private theorem hPK_v46_1 : pluckerChunk 114 31 31 12 145 21 16 cML_v46 rIL_v46 260 40 96 389065 10341680 = (861305, 34643760) := by decide +kernel
private theorem hPK_v46_2 : pluckerChunk 114 31 31 12 145 21 16 cML_v46 rIL_v46 260 40 56 861305 34643760 = (947722, 41907766) := by decide +kernel
private theorem hPK_v46_3 : pluckerChunk 114 31 31 12 145 21 16 cML_v46 rIL_v46 260 40 16 947722 41907766 = (947722, 41907766) := by decide +kernel
private theorem hPK_v46_4 : pluckerChunk 114 31 31 12 145 21 16 cML_v46 rIL_v46 260 16 0 947722 41907766 = (947722, 41907766) := by decide +kernel
private theorem hPK_v46 : pluckerUGFast 114 31 31 12 145 21 = (947722, 41907766) := by
  apply pluckerUGFast_of_chunk hMF_v46 hsB_v46 hML_v46 hRL_v46
  rw [show 31 + 145 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_v46_0]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_v46_1]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_v46_2]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_v46_3]
  exact hPK_v46_4

theorem entry46_3201 : proved 3201 3349 sheet46 := by
  change skewCheck 3201 3349 8500000 10 ⟨83, 114, 31, 31, 12, 21, 329⟩ = true
  exact skewCheck_of_vals hTS_v46 hTR_v46 hPK_z46 hPK_v46 (by decide +kernel)

def sheet62 : Device := ⟨⟨67, 92, 28, 28, 11, 19, 168⟩, 189, 0⟩

private def cML_z62 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_z62 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210]
private theorem hMF_z62 : cFastB 28 28 11 120 28 28 = 216 := by decide +kernel
private theorem hsB_z62 : Nat.sqrt 216 = 14 := by decide +kernel
private theorem hML_z62 : buildCMid 28 28 11 120 (nmin (92 + 1) 28) 0 = cML_z62 := by decide +kernel
private theorem hRL_z62 : buildRInf 0 216 200 1 = rIL_z62 := by decide +kernel
private theorem hPK_z62_0 : pluckerChunk 92 28 28 11 120 0 14 cML_z62 rIL_z62 216 40 108 0 0 = (357167, 1776147) := by decide +kernel
private theorem hPK_z62_1 : pluckerChunk 92 28 28 11 120 0 14 cML_z62 rIL_z62 216 40 68 357167 1776147 = (792834, 13097105) := by decide +kernel
private theorem hPK_z62_2 : pluckerChunk 92 28 28 11 120 0 14 cML_z62 rIL_z62 216 40 28 792834 13097105 = (899219, 19404780) := by decide +kernel
private theorem hPK_z62_3 : pluckerChunk 92 28 28 11 120 0 14 cML_z62 rIL_z62 216 28 0 899219 19404780 = (899219, 19404780) := by decide +kernel
private theorem hPK_z62 : pluckerUGFast 92 28 28 11 120 0 = (899219, 19404780) := by
  apply pluckerUGFast_of_chunk hMF_z62 hsB_z62 hML_z62 hRL_z62
  rw [show 28 + 120 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_z62_0]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_z62_1]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_z62_2]
  exact hPK_z62_3
private def cML_v62 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_v62 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192]
private theorem hMF_v62 : cFastB 28 28 11 120 28 28 = 216 := by decide +kernel
private theorem hsB_v62 : Nat.sqrt 216 = 14 := by decide +kernel
private theorem hML_v62 : buildCMid 28 28 11 120 (nmin (92 + 1) 28) 0 = cML_v62 := by decide +kernel
private theorem hRL_v62 : buildRInf 19 216 200 1 = rIL_v62 := by decide +kernel
private theorem hTS_v62 : triStatsFast 92 28 28 11 = (17064, 900198, 301766) := by decide +kernel
private theorem hTR_v62_0 : triRankChunk 67 28 28 11 80 13 0 = 307159 := by decide +kernel
private theorem hTR_v62_1 : triRankChunk 67 28 28 11 13 0 307159 = 333494 := by decide +kernel
private theorem hTR_v62 : triRankFastB 67 92 28 28 11 = 333494 := by
  apply triRankFastB_of_chunk
  rw [show 92 + 1 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_v62_0]
  exact hTR_v62_1
private theorem hPK_v62_0 : pluckerChunk 92 28 28 11 120 19 14 cML_v62 rIL_v62 216 40 108 0 0 = (259697, 6593453) := by decide +kernel
private theorem hPK_v62_1 : pluckerChunk 92 28 28 11 120 19 14 cML_v62 rIL_v62 216 40 68 259697 6593453 = (469767, 17033256) := by decide +kernel
private theorem hPK_v62_2 : pluckerChunk 92 28 28 11 120 19 14 cML_v62 rIL_v62 216 40 28 469767 17033256 = (473317, 17317498) := by decide +kernel
private theorem hPK_v62_3 : pluckerChunk 92 28 28 11 120 19 14 cML_v62 rIL_v62 216 28 0 473317 17317498 = (473317, 17317498) := by decide +kernel
private theorem hPK_v62 : pluckerUGFast 92 28 28 11 120 19 = (473317, 17317498) := by
  apply pluckerUGFast_of_chunk hMF_v62 hsB_v62 hML_v62 hRL_v62
  rw [show 28 + 120 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_v62_0]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_v62_1]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_v62_2]
  exact hPK_v62_3

theorem entry62_2601 : proved 2601 2900 sheet62 := by
  change skewCheck 2601 2900 189 0 ⟨67, 92, 28, 28, 11, 19, 168⟩ = true
  exact skewCheck_of_vals hTS_v62 hTR_v62 hPK_z62 hPK_v62 (by decide +kernel)

def sheet78 : Device := ⟨⟨54, 74, 22, 22, 9, 3, 86⟩, 25000, 7⟩

private def cML_z78 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_z78 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem hMF_z78 : cFastB 22 22 9 96 22 22 = 140 := by decide +kernel
private theorem hsB_z78 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem hML_z78 : buildCMid 22 22 9 96 (nmin (74 + 1) 22) 0 = cML_z78 := by decide +kernel
private theorem hRL_z78 : buildRInf 7 140 200 1 = rIL_z78 := by decide +kernel
private theorem hPK_z78_0 : pluckerChunk 74 22 22 9 96 7 11 cML_z78 rIL_z78 140 40 78 0 0 = (176454, 2667065) := by decide +kernel
private theorem hPK_z78_1 : pluckerChunk 74 22 22 9 96 7 11 cML_z78 rIL_z78 140 40 38 176454 2667065 = (270324, 6444022) := by decide +kernel
private theorem hPK_z78_2 : pluckerChunk 74 22 22 9 96 7 11 cML_z78 rIL_z78 140 38 0 270324 6444022 = (270338, 6445031) := by decide +kernel
private theorem hPK_z78 : pluckerUGFast 74 22 22 9 96 7 = (270338, 6445031) := by
  apply pluckerUGFast_of_chunk hMF_z78 hsB_z78 hML_z78 hRL_z78
  rw [show 22 + 96 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_z78_0]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_z78_1]
  exact hPK_z78_2
private def cML_v78 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_v78 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138]
private theorem hMF_v78 : cFastB 22 22 9 96 22 22 = 140 := by decide +kernel
private theorem hsB_v78 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem hML_v78 : buildCMid 22 22 9 96 (nmin (74 + 1) 22) 0 = cML_v78 := by decide +kernel
private theorem hRL_v78 : buildRInf 3 140 200 1 = rIL_v78 := by decide +kernel
private theorem hTS_v78 : triStatsFast 74 22 22 9 = (8960, 379085, 124890) := by decide +kernel
private theorem hTR_v78_0 : triRankChunk 54 22 22 9 75 0 0 = 142499 := by decide +kernel
private theorem hTR_v78 : triRankFastB 54 74 22 22 9 = 142499 := by
  apply triRankFastB_of_chunk
  exact hTR_v78_0
private theorem hPK_v78_0 : pluckerChunk 74 22 22 9 96 3 11 cML_v78 rIL_v78 140 40 78 0 0 = (194033, 2021574) := by decide +kernel
private theorem hPK_v78_1 : pluckerChunk 74 22 22 9 96 3 11 cML_v78 rIL_v78 140 40 38 194033 2021574 = (318648, 6500512) := by decide +kernel
private theorem hPK_v78_2 : pluckerChunk 74 22 22 9 96 3 11 cML_v78 rIL_v78 140 38 0 318648 6500512 = (320098, 6594683) := by decide +kernel
private theorem hPK_v78 : pluckerUGFast 74 22 22 9 96 3 = (320098, 6594683) := by
  apply pluckerUGFast_of_chunk hMF_v78 hsB_v78 hML_v78 hRL_v78
  rw [show 22 + 96 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_v78_0]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_v78_1]
  exact hPK_v78_2

theorem entry78_3001 : proved 3001 3349 sheet78 := by
  change skewCheck 3001 3349 25000 7 ⟨54, 74, 22, 22, 9, 3, 86⟩ = true
  exact skewCheck_of_vals hTS_v78 hTR_v78 hPK_z78 hPK_v78 (by decide +kernel)

def sheet94 : Device := ⟨⟨46, 63, 17, 17, 6, 1, 126⟩, 25000, 6⟩

private def cML_z94 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_z94 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81]
private theorem hMF_z94 : cFastB 17 17 6 80 17 17 = 84 := by decide +kernel
private theorem hsB_z94 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem hML_z94 : buildCMid 17 17 6 80 (nmin (63 + 1) 17) 0 = cML_z94 := by decide +kernel
private theorem hRL_z94 : buildRInf 6 84 200 1 = rIL_z94 := by decide +kernel
private theorem hPK_z94_0 : pluckerChunk 63 17 17 6 80 6 9 cML_z94 rIL_z94 84 40 57 0 0 = (94832, 1500525) := by decide +kernel
private theorem hPK_z94_1 : pluckerChunk 63 17 17 6 80 6 9 cML_z94 rIL_z94 84 40 17 94832 1500525 = (119728, 2493878) := by decide +kernel
private theorem hPK_z94_2 : pluckerChunk 63 17 17 6 80 6 9 cML_z94 rIL_z94 84 17 0 119728 2493878 = (119728, 2493878) := by decide +kernel
private theorem hPK_z94 : pluckerUGFast 63 17 17 6 80 6 = (119728, 2493878) := by
  apply pluckerUGFast_of_chunk hMF_z94 hsB_z94 hML_z94 hRL_z94
  rw [show 17 + 80 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_z94_0]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_z94_1]
  exact hPK_z94_2
private def cML_v94 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_v94 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem hMF_v94 : cFastB 17 17 6 80 17 17 = 84 := by decide +kernel
private theorem hsB_v94 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem hML_v94 : buildCMid 17 17 6 80 (nmin (63 + 1) 17) 0 = cML_v94 := by decide +kernel
private theorem hRL_v94 : buildRInf 1 84 200 1 = rIL_v94 := by decide +kernel
private theorem hTS_v94 : triStatsFast 63 17 17 6 = (4662, 165998, 49168) := by decide +kernel
private theorem hTR_v94_0 : triRankChunk 46 17 17 6 64 0 0 = 64456 := by decide +kernel
private theorem hTR_v94 : triRankFastB 46 63 17 17 6 = 64456 := by
  apply triRankFastB_of_chunk
  exact hTR_v94_0
private theorem hPK_v94_0 : pluckerChunk 63 17 17 6 80 1 9 cML_v94 rIL_v94 84 40 57 0 0 = (111153, 1072399) := by decide +kernel
private theorem hPK_v94_1 : pluckerChunk 63 17 17 6 80 1 9 cML_v94 rIL_v94 84 40 17 111153 1072399 = (154355, 2567436) := by decide +kernel
private theorem hPK_v94_2 : pluckerChunk 63 17 17 6 80 1 9 cML_v94 rIL_v94 84 17 0 154355 2567436 = (154355, 2567436) := by decide +kernel
private theorem hPK_v94 : pluckerUGFast 63 17 17 6 80 1 = (154355, 2567436) := by
  apply pluckerUGFast_of_chunk hMF_v94 hsB_v94 hML_v94 hRL_v94
  rw [show 17 + 80 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_v94_0]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_v94_1]
  exact hPK_v94_2

theorem entry94_2901 : proved 2901 3349 sheet94 := by
  change skewCheck 2901 3349 25000 6 ⟨46, 63, 17, 17, 6, 1, 126⟩ = true
  exact skewCheck_of_vals hTS_v94 hTR_v94 hPK_z94 hPK_v94 (by decide +kernel)

def sheet110 : Device := ⟨⟨37, 50, 15, 15, 6, 2, 81⟩, 85, 0⟩

private def cML_z110 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_z110 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem hMF_z110 : cFastB 15 15 6 65 15 15 = 70 := by decide +kernel
private theorem hsB_z110 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_z110 : buildCMid 15 15 6 65 (nmin (50 + 1) 15) 0 = cML_z110 := by decide +kernel
private theorem hRL_z110 : buildRInf 0 70 200 1 = rIL_z110 := by decide +kernel
private theorem hPK_z110_0 : pluckerChunk 50 15 15 6 65 0 8 cML_z110 rIL_z110 70 40 40 0 0 = (72279, 604149) := by decide +kernel
private theorem hPK_z110_1 : pluckerChunk 50 15 15 6 65 0 8 cML_z110 rIL_z110 70 40 0 72279 604149 = (87073, 1053461) := by decide +kernel
private theorem hPK_z110 : pluckerUGFast 50 15 15 6 65 0 = (87073, 1053461) := by
  apply pluckerUGFast_of_chunk hMF_z110 hsB_z110 hML_z110 hRL_z110
  rw [show 15 + 65 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_z110_0]
  exact hPK_z110_1
private def cML_v110 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_v110 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63]
private theorem hMF_v110 : cFastB 15 15 6 65 15 15 = 70 := by decide +kernel
private theorem hsB_v110 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_v110 : buildCMid 15 15 6 65 (nmin (50 + 1) 15) 0 = cML_v110 := by decide +kernel
private theorem hRL_v110 : buildRInf 2 70 200 1 = rIL_v110 := by decide +kernel
private theorem hTS_v110 : triStatsFast 50 15 15 6 = (3045, 87115, 28679) := by decide +kernel
private theorem hTR_v110_0 : triRankChunk 37 15 15 6 51 0 0 = 33998 := by decide +kernel
private theorem hTR_v110 : triRankFastB 37 50 15 15 6 = 33998 := by
  apply triRankFastB_of_chunk
  exact hTR_v110_0
private theorem hPK_v110_0 : pluckerChunk 50 15 15 6 65 2 8 cML_v110 rIL_v110 70 40 40 0 0 = (64867, 733936) := by decide +kernel
private theorem hPK_v110_1 : pluckerChunk 50 15 15 6 65 2 8 cML_v110 rIL_v110 70 40 0 64867 733936 = (74053, 1041045) := by decide +kernel
private theorem hPK_v110 : pluckerUGFast 50 15 15 6 65 2 = (74053, 1041045) := by
  apply pluckerUGFast_of_chunk hMF_v110 hsB_v110 hML_v110 hRL_v110
  rw [show 15 + 65 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_v110_0]
  exact hPK_v110_1

theorem entry110_3201 : proved 3201 3349 sheet110 := by
  change skewCheck 3201 3349 85 0 ⟨37, 50, 15, 15, 6, 2, 81⟩ = true
  exact skewCheck_of_vals hTS_v110 hTR_v110 hPK_z110 hPK_v110 (by decide +kernel)


end Koala7039.Projection.Cases
