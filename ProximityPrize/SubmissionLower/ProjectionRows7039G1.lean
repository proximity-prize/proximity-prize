import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
namespace Koala7039.Projection
open Koala7000.MiddleBanks
def device1 : Device := ⟨⟨188, 257, 77, 77, 28, 44, 228⟩, 25000000, 28⟩

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 696, 725, 754, 783, 812, 841, 870, 899, 928, 957, 986, 1015, 1044, 1072, 1099, 1125, 1150, 1174, 1197, 1219, 1240, 1260, 1279, 1297, 1314, 1330, 1345, 1359, 1372, 1384, 1395, 1405, 1414, 1422, 1429, 1435, 1440, 1444, 1447, 1449]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 674, 718, 762, 807, 852, 898, 944, 991, 1038, 1086, 1134, 1183, 1232, 1282, 1332, 1383, 1434]
private theorem hMF_z1 : cFastB 77 77 28 334 77 77 = 1450 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 1450 = 38 := by decide +kernel
private theorem hML_z1 : buildCMid 77 77 28 334 (nmin (257 + 1) 77) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 28 1450 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 257 77 77 28 334 28 38 cML_z1 rIL_z1 1450 40 371 0 0 = (1258201, 40267743) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 257 77 77 28 334 28 38 cML_z1 rIL_z1 1450 40 331 1258201 40267743 = (8476803, 304063857) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 257 77 77 28 334 28 38 cML_z1 rIL_z1 1450 40 291 8476803 304063857 = (17687255, 860082728) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 257 77 77 28 334 28 38 cML_z1 rIL_z1 1450 40 251 17687255 860082728 = (24579455, 1550785828) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 257 77 77 28 334 28 38 cML_z1 rIL_z1 1450 40 211 24579455 1550785828 = (29151655, 2190824928) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 257 77 77 28 334 28 38 cML_z1 rIL_z1 1450 40 171 29151655 2190824928 = (31404770, 2594750249) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 257 77 77 28 334 28 38 cML_z1 rIL_z1 1450 40 131 31404770 2594750249 = (31747370, 2668603700) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 257 77 77 28 334 28 38 cML_z1 rIL_z1 1450 40 91 31747370 2668603700 = (31747370, 2668603700) := by decide +kernel
private theorem hPK_z1_8 : pluckerChunk 257 77 77 28 334 28 38 cML_z1 rIL_z1 1450 40 51 31747370 2668603700 = (31747370, 2668603700) := by decide +kernel
private theorem hPK_z1_9 : pluckerChunk 257 77 77 28 334 28 38 cML_z1 rIL_z1 1450 40 11 31747370 2668603700 = (31747370, 2668603700) := by decide +kernel
private theorem hPK_z1_10 : pluckerChunk 257 77 77 28 334 28 38 cML_z1 rIL_z1 1450 11 0 31747370 2668603700 = (31747370, 2668603700) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 257 77 77 28 334 28 = (31747370, 2668603700) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 77 + 334 = 40 + 371 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 371 = 40 + 331 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 331 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_7]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_8]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_9]
  exact hPK_z1_10
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 696, 725, 754, 783, 812, 841, 870, 899, 928, 957, 986, 1015, 1044, 1072, 1099, 1125, 1150, 1174, 1197, 1219, 1240, 1260, 1279, 1297, 1314, 1330, 1345, 1359, 1372, 1384, 1395, 1405, 1414, 1422, 1429, 1435, 1440, 1444, 1447, 1449]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200, 1261, 1323, 1387]
private theorem hMF_v1 : cFastB 77 77 28 334 77 77 = 1450 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 1450 = 38 := by decide +kernel
private theorem hML_v1 : buildCMid 77 77 28 334 (nmin (257 + 1) 77) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 44 1450 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 257 77 77 28 = (318275, 46823400, 15414805) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 188 77 77 28 80 178 0 = 750599 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 188 77 77 28 80 98 750599 = 6888700 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 188 77 77 28 80 18 6888700 = 17265215 := by decide +kernel
private theorem hTR_v1_3 : triRankChunk 188 77 77 28 18 0 17265215 = 17465000 := by decide +kernel
private theorem hTR_v1 : triRankFastB 188 257 77 77 28 = 17465000 := by
  apply triRankFastB_of_chunk
  rw [show 257 + 1 = 80 + 178 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 178 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_2]
  exact hTR_v1_3
private theorem hPK_v1_0 : pluckerChunk 257 77 77 28 334 44 38 cML_v1 rIL_v1 1450 40 371 0 0 = (1163001, 55831935) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 257 77 77 28 334 44 38 cML_v1 rIL_v1 1450 40 331 1163001 55831935 = (7773459, 403364273) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 257 77 77 28 334 44 38 cML_v1 rIL_v1 1450 40 291 7773459 403364273 = (16027304, 1037711795) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 257 77 77 28 334 44 38 cML_v1 rIL_v1 1450 40 251 16027304 1037711795 = (21961064, 1730330055) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 257 77 77 28 334 44 38 cML_v1 rIL_v1 1450 40 211 21961064 1730330055 = (25574824, 2295609115) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 257 77 77 28 334 44 38 cML_v1 rIL_v1 1450 40 171 25574824 2295609115 = (26901799, 2554515045) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 257 77 77 28 334 44 38 cML_v1 rIL_v1 1450 40 131 26901799 2554515045 = (26950163, 2565734586) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 257 77 77 28 334 44 38 cML_v1 rIL_v1 1450 40 91 26950163 2565734586 = (26950163, 2565734586) := by decide +kernel
private theorem hPK_v1_8 : pluckerChunk 257 77 77 28 334 44 38 cML_v1 rIL_v1 1450 40 51 26950163 2565734586 = (26950163, 2565734586) := by decide +kernel
private theorem hPK_v1_9 : pluckerChunk 257 77 77 28 334 44 38 cML_v1 rIL_v1 1450 40 11 26950163 2565734586 = (26950163, 2565734586) := by decide +kernel
private theorem hPK_v1_10 : pluckerChunk 257 77 77 28 334 44 38 cML_v1 rIL_v1 1450 11 0 26950163 2565734586 = (26950163, 2565734586) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 257 77 77 28 334 44 = (26950163, 2565734586) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 77 + 334 = 40 + 371 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 371 = 40 + 331 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 331 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_7]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_8]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_9]
  exact hPK_v1_10

theorem checked1_2901 : proved 2901 3322 device1 := by
  change skewCheck 2901 3322 25000000 28 ⟨188, 257, 77, 77, 28, 44, 228⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)


theorem checked1_3001 : proved 3001 3322 device1 := by
  change skewCheck 3001 3322 25000000 28 ⟨188, 257, 77, 77, 28, 44, 228⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

def device6 : Device := ⟨⟨129, 176, 53, 53, 19, 24, 178⟩, 8500000, 19⟩

private def cML_z6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 470, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_z6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690]
private theorem hMF_z6 : cFastB 53 53 19 229 53 53 = 700 := by decide +kernel
private theorem hsB_z6 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem hML_z6 : buildCMid 53 53 19 229 (nmin (176 + 1) 53) 0 = cML_z6 := by decide +kernel
private theorem hRL_z6 : buildRInf 19 700 200 1 = rIL_z6 := by decide +kernel
private theorem hPK_z6_0 : pluckerChunk 176 53 53 19 229 19 26 cML_z6 rIL_z6 700 40 242 0 0 = (829801, 19102326) := by decide +kernel
private theorem hPK_z6_1 : pluckerChunk 176 53 53 19 229 19 26 cML_z6 rIL_z6 700 40 202 829801 19102326 = (3866719, 125152205) := by decide +kernel
private theorem hPK_z6_2 : pluckerChunk 176 53 53 19 229 19 26 cML_z6 rIL_z6 700 40 162 3866719 125152205 = (6043919, 280872605) := by decide +kernel
private theorem hPK_z6_3 : pluckerChunk 176 53 53 19 229 19 26 cML_z6 rIL_z6 700 40 122 6043919 280872605 = (7101124, 397408878) := by decide +kernel
private theorem hPK_z6_4 : pluckerChunk 176 53 53 19 229 19 26 cML_z6 rIL_z6 700 40 82 7101124 397408878 = (7231774, 416189790) := by decide +kernel
private theorem hPK_z6_5 : pluckerChunk 176 53 53 19 229 19 26 cML_z6 rIL_z6 700 40 42 7231774 416189790 = (7231774, 416189790) := by decide +kernel
private theorem hPK_z6_6 : pluckerChunk 176 53 53 19 229 19 26 cML_z6 rIL_z6 700 40 2 7231774 416189790 = (7231774, 416189790) := by decide +kernel
private theorem hPK_z6_7 : pluckerChunk 176 53 53 19 229 19 26 cML_z6 rIL_z6 700 2 0 7231774 416189790 = (7231774, 416189790) := by decide +kernel
private theorem hPK_z6 : pluckerUGFast 176 53 53 19 229 19 = (7231774, 416189790) := by
  apply pluckerUGFast_of_chunk hMF_z6 hsB_z6 hML_z6 hRL_z6
  rw [show 53 + 229 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_0]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_1]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_2]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_3]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_4]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_5]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_6]
  exact hPK_z6_7
private def cML_v6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 470, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_v6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660]
private theorem hMF_v6 : cFastB 53 53 19 229 53 53 = 700 := by decide +kernel
private theorem hsB_v6 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem hML_v6 : buildCMid 53 53 19 229 (nmin (176 + 1) 53) 0 = cML_v6 := by decide +kernel
private theorem hRL_v6 : buildRInf 24 700 200 1 = rIL_v6 := by decide +kernel
private theorem hTS_v6 : triStatsFast 176 53 53 19 = (105350, 10619350, 3497760) := by decide +kernel
private theorem hTR_v6_0 : triRankChunk 129 53 53 19 80 97 0 = 588647 := by decide +kernel
private theorem hTR_v6_1 : triRankChunk 129 53 53 19 80 17 588647 = 3869588 := by decide +kernel
private theorem hTR_v6_2 : triRankChunk 129 53 53 19 17 0 3869588 = 3982961 := by decide +kernel
private theorem hTR_v6 : triRankFastB 129 176 53 53 19 = 3982961 := by
  apply triRankFastB_of_chunk
  rw [show 176 + 1 = 80 + 97 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_0]
  rw [show 97 = 80 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_1]
  exact hTR_v6_2
private theorem hPK_v6_0 : pluckerChunk 176 53 53 19 229 24 26 cML_v6 rIL_v6 700 40 242 0 0 = (800051, 22419136) := by decide +kernel
private theorem hPK_v6_1 : pluckerChunk 176 53 53 19 229 24 26 cML_v6 rIL_v6 700 40 202 800051 22419136 = (3700563, 138725331) := by decide +kernel
private theorem hPK_v6_2 : pluckerChunk 176 53 53 19 229 24 26 cML_v6 rIL_v6 700 40 162 3700563 138725331 = (5728163, 294470331) := by decide +kernel
private theorem hPK_v6_3 : pluckerChunk 176 53 53 19 229 24 26 cML_v6 rIL_v6 700 40 122 5728163 294470331 = (6636019, 399092179) := by decide +kernel
private theorem hPK_v6_4 : pluckerChunk 176 53 53 19 229 24 26 cML_v6 rIL_v6 700 40 82 6636019 399092179 = (6708133, 409802482) := by decide +kernel
private theorem hPK_v6_5 : pluckerChunk 176 53 53 19 229 24 26 cML_v6 rIL_v6 700 40 42 6708133 409802482 = (6708133, 409802482) := by decide +kernel
private theorem hPK_v6_6 : pluckerChunk 176 53 53 19 229 24 26 cML_v6 rIL_v6 700 40 2 6708133 409802482 = (6708133, 409802482) := by decide +kernel
private theorem hPK_v6_7 : pluckerChunk 176 53 53 19 229 24 26 cML_v6 rIL_v6 700 2 0 6708133 409802482 = (6708133, 409802482) := by decide +kernel
private theorem hPK_v6 : pluckerUGFast 176 53 53 19 229 24 = (6708133, 409802482) := by
  apply pluckerUGFast_of_chunk hMF_v6 hsB_v6 hML_v6 hRL_v6
  rw [show 53 + 229 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_0]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_1]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_2]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_3]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_4]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_5]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_6]
  exact hPK_v6_7

theorem checked6_2601 : proved 2601 2900 device6 := by
  change skewCheck 2601 2900 8500000 19 ⟨129, 176, 53, 53, 19, 24, 178⟩ = true
  exact skewCheck_of_vals hTS_v6 hTR_v6 hPK_z6 hPK_v6 (by decide +kernel)

def device11 : Device := ⟨⟨98, 134, 40, 40, 18, 40, 325⟩, 319, 3⟩

private def cML_z11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 284, 301, 317, 332, 346, 359, 371, 382, 392, 401, 409, 416, 422, 427, 431, 434, 436]
private def rIL_z11 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423]
private theorem hMF_z11 : cFastB 40 40 18 174 40 40 = 437 := by decide +kernel
private theorem hsB_z11 : Nat.sqrt 437 = 20 := by decide +kernel
private theorem hML_z11 : buildCMid 40 40 18 174 (nmin (134 + 1) 40) 0 = cML_z11 := by decide +kernel
private theorem hRL_z11 : buildRInf 3 437 200 1 = rIL_z11 := by decide +kernel
private theorem hPK_z11_0 : pluckerChunk 134 40 40 18 174 3 20 cML_z11 rIL_z11 437 40 174 0 0 = (674754, 4746696) := by decide +kernel
private theorem hPK_z11_1 : pluckerChunk 134 40 40 18 174 3 20 cML_z11 rIL_z11 437 40 134 674754 4746696 = (2282459, 40079015) := by decide +kernel
private theorem hPK_z11_2 : pluckerChunk 134 40 40 18 174 3 20 cML_z11 rIL_z11 437 40 94 2282459 40079015 = (3215639, 95166815) := by decide +kernel
private theorem hPK_z11_3 : pluckerChunk 134 40 40 18 174 3 20 cML_z11 rIL_z11 437 40 54 3215639 95166815 = (3476274, 119640926) := by decide +kernel
private theorem hPK_z11_4 : pluckerChunk 134 40 40 18 174 3 20 cML_z11 rIL_z11 437 40 14 3476274 119640926 = (3477279, 119767269) := by decide +kernel
private theorem hPK_z11_5 : pluckerChunk 134 40 40 18 174 3 20 cML_z11 rIL_z11 437 14 0 3477279 119767269 = (3477279, 119767269) := by decide +kernel
private theorem hPK_z11 : pluckerUGFast 134 40 40 18 174 3 = (3477279, 119767269) := by
  apply pluckerUGFast_of_chunk hMF_z11 hsB_z11 hML_z11 hRL_z11
  rw [show 40 + 174 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_z11_0]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_z11_1]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_z11_2]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_z11_3]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_z11_4]
  exact hPK_z11_5
private def cML_v11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 284, 301, 317, 332, 346, 359, 371, 382, 392, 401, 409, 416, 422, 427, 431, 434, 436]
private def rIL_v11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432]
private theorem hMF_v11 : cFastB 40 40 18 174 40 40 = 437 := by decide +kernel
private theorem hsB_v11 : Nat.sqrt 437 = 20 := by decide +kernel
private theorem hML_v11 : buildCMid 40 40 18 174 (nmin (134 + 1) 40) 0 = cML_v11 := by decide +kernel
private theorem hRL_v11 : buildRInf 40 437 200 1 = rIL_v11 := by decide +kernel
private theorem hTS_v11 : triStatsFast 134 40 40 18 = (50255, 3853466, 1293957) := by decide +kernel
private theorem hTR_v11_0 : triRankChunk 98 40 40 18 80 55 0 = 493458 := by decide +kernel
private theorem hTR_v11_1 : triRankChunk 98 40 40 18 55 0 493458 = 1442622 := by decide +kernel
private theorem hTR_v11 : triRankFastB 98 134 40 40 18 = 1442622 := by
  apply triRankFastB_of_chunk
  rw [show 134 + 1 = 80 + 55 by decide, triRankChunk_add, Nat.zero_add, hTR_v11_0]
  exact hTR_v11_1
private theorem hPK_v11_0 : pluckerChunk 134 40 40 18 174 40 20 cML_v11 rIL_v11 437 40 174 0 0 = (454707, 20036337) := by decide +kernel
private theorem hPK_v11_1 : pluckerChunk 134 40 40 18 174 40 20 cML_v11 rIL_v11 437 40 134 454707 20036337 = (1330289, 74895959) := by decide +kernel
private theorem hPK_v11_2 : pluckerChunk 134 40 40 18 174 40 20 cML_v11 rIL_v11 437 40 94 1330289 74895959 = (1535078, 94738938) := by decide +kernel
private theorem hPK_v11_3 : pluckerChunk 134 40 40 18 174 40 20 cML_v11 rIL_v11 437 40 54 1535078 94738938 = (1535078, 94738938) := by decide +kernel
private theorem hPK_v11_4 : pluckerChunk 134 40 40 18 174 40 20 cML_v11 rIL_v11 437 40 14 1535078 94738938 = (1535078, 94738938) := by decide +kernel
private theorem hPK_v11_5 : pluckerChunk 134 40 40 18 174 40 20 cML_v11 rIL_v11 437 14 0 1535078 94738938 = (1535078, 94738938) := by decide +kernel
private theorem hPK_v11 : pluckerUGFast 134 40 40 18 174 40 = (1535078, 94738938) := by
  apply pluckerUGFast_of_chunk hMF_v11 hsB_v11 hML_v11 hRL_v11
  rw [show 40 + 174 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_v11_0]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_v11_1]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_v11_2]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_v11_3]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_v11_4]
  exact hPK_v11_5

theorem checked11_2901 : proved 2901 3322 device11 := by
  change skewCheck 2901 3322 319 3 ⟨98, 134, 40, 40, 18, 40, 325⟩ = true
  exact skewCheck_of_vals hTS_v11 hTR_v11 hPK_z11 hPK_v11 (by decide +kernel)


theorem checked11_3001 : proved 3001 3322 device11 := by
  change skewCheck 3001 3322 319 3 ⟨98, 134, 40, 40, 18, 40, 325⟩ = true
  exact skewCheck_of_vals hTS_v11 hTR_v11 hPK_z11 hPK_v11 (by decide +kernel)

def device16 : Device := ⟨⟨57, 78, 23, 23, 8, 3, 101⟩, 8500000, 8⟩

private def cML_z16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_z16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132]
private theorem hMF_z16 : cFastB 23 23 8 101 23 23 = 144 := by decide +kernel
private theorem hsB_z16 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem hML_z16 : buildCMid 23 23 8 101 (nmin (78 + 1) 23) 0 = cML_z16 := by decide +kernel
private theorem hRL_z16 : buildRInf 8 144 200 1 = rIL_z16 := by decide +kernel
private theorem hPK_z16_0 : pluckerChunk 78 23 23 8 101 8 12 cML_z16 rIL_z16 144 40 84 0 0 = (189545, 3030095) := by decide +kernel
private theorem hPK_z16_1 : pluckerChunk 78 23 23 8 101 8 12 cML_z16 rIL_z16 144 40 44 189545 3030095 = (302170, 7728152) := by decide +kernel
private theorem hPK_z16_2 : pluckerChunk 78 23 23 8 101 8 12 cML_z16 rIL_z16 144 40 4 302170 7728152 = (302439, 7747667) := by decide +kernel
private theorem hPK_z16_3 : pluckerChunk 78 23 23 8 101 8 12 cML_z16 rIL_z16 144 4 0 302439 7747667 = (302439, 7747667) := by decide +kernel
private theorem hPK_z16 : pluckerUGFast 78 23 23 8 101 8 = (302439, 7747667) := by
  apply pluckerUGFast_of_chunk hMF_z16 hsB_z16 hML_z16 hRL_z16
  rw [show 23 + 101 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_z16_0]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_z16_1]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_z16_2]
  exact hPK_z16_3
private def cML_v16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_v16 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138]
private theorem hMF_v16 : cFastB 23 23 8 101 23 23 = 144 := by decide +kernel
private theorem hsB_v16 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem hML_v16 : buildCMid 23 23 8 101 (nmin (78 + 1) 23) 0 = cML_v16 := by decide +kernel
private theorem hRL_v16 : buildRInf 3 144 200 1 = rIL_v16 := by decide +kernel
private theorem hTS_v16 : triStatsFast 78 23 23 8 = (9720, 432960, 138540) := by decide +kernel
private theorem hTR_v16_0 : triRankChunk 57 23 23 8 79 0 0 = 163763 := by decide +kernel
private theorem hTR_v16 : triRankFastB 57 78 23 23 8 = 163763 := by
  apply triRankFastB_of_chunk
  exact hTR_v16_0
private theorem hPK_v16_0 : pluckerChunk 78 23 23 8 101 3 12 cML_v16 rIL_v16 144 40 84 0 0 = (211183, 2164976) := by decide +kernel
private theorem hPK_v16_1 : pluckerChunk 78 23 23 8 101 3 12 cML_v16 rIL_v16 144 40 44 211183 2164976 = (363222, 7663899) := by decide +kernel
private theorem hPK_v16_2 : pluckerChunk 78 23 23 8 101 3 12 cML_v16 rIL_v16 144 40 4 363222 7663899 = (367716, 7957357) := by decide +kernel
private theorem hPK_v16_3 : pluckerChunk 78 23 23 8 101 3 12 cML_v16 rIL_v16 144 4 0 367716 7957357 = (367716, 7957357) := by decide +kernel
private theorem hPK_v16 : pluckerUGFast 78 23 23 8 101 3 = (367716, 7957357) := by
  apply pluckerUGFast_of_chunk hMF_v16 hsB_v16 hML_v16 hRL_v16
  rw [show 23 + 101 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_v16_0]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_v16_1]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_v16_2]
  exact hPK_v16_3

theorem checked16_3001 : proved 3001 3322 device16 := by
  change skewCheck 3001 3322 8500000 8 ⟨57, 78, 23, 23, 8, 3, 101⟩ = true
  exact skewCheck_of_vals hTS_v16 hTR_v16 hPK_z16 hPK_v16 (by decide +kernel)


end Koala7039.Projection
