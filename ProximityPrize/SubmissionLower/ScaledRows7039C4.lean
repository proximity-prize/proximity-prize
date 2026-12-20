import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet4 : Device := ⟨⟨166, 228, 64, 60, 23, 60, 652⟩, 20000000, 23⟩

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 684, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853, 894, 936, 978]
private theorem hMF_z4 : cFastB 64 60 23 292 60 64 = 998 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 998 = 31 := by decide +kernel
private theorem hML_z4 : buildCMid 64 60 23 292 (nmin (228 + 1) 60) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 23 998 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 228 64 60 23 292 23 31 cML_z4 rIL_z4 998 40 316 0 0 = (1115401, 30125002) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 228 64 60 23 292 23 31 cML_z4 rIL_z4 998 40 276 1115401 30125002 = (6565874, 218923482) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 228 64 60 23 292 23 31 cML_z4 rIL_z4 998 40 236 6565874 218923482 = (11746034, 565554162) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 228 64 60 23 292 23 31 cML_z4 rIL_z4 998 40 196 11746034 565554162 = (15329394, 947676042) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 228 64 60 23 292 23 31 cML_z4 rIL_z4 998 40 156 15329394 947676042 = (17315954, 1237545122) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 228 64 60 23 292 23 31 cML_z4 rIL_z4 998 40 116 17315954 1237545122 = (17798788, 1325480637) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 228 64 60 23 292 23 31 cML_z4 rIL_z4 998 40 76 17798788 1325480637 = (17799076, 1325544589) := by decide +kernel
private theorem hPK_z4_7 : pluckerChunk 228 64 60 23 292 23 31 cML_z4 rIL_z4 998 40 36 17799076 1325544589 = (17799076, 1325544589) := by decide +kernel
private theorem hPK_z4_8 : pluckerChunk 228 64 60 23 292 23 31 cML_z4 rIL_z4 998 36 0 17799076 1325544589 = (17799076, 1325544589) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 228 64 60 23 292 23 = (17799076, 1325544589) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 64 + 292 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_6]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_7]
  exact hPK_z4_8
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 684, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem hMF_v4 : cFastB 64 60 23 292 60 64 = 998 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 998 = 31 := by decide +kernel
private theorem hML_v4 : buildCMid 64 60 23 292 (nmin (228 + 1) 60) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 60 998 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 228 64 60 23 = (196906, 25474539, 7883359) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 166 64 60 23 80 149 0 = 532144 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 166 64 60 23 80 69 532144 = 5194523 := by decide +kernel
private theorem hTR_v4_2 : triRankChunk 166 64 60 23 69 0 5194523 = 9611980 := by decide +kernel
private theorem hTR_v4 : triRankFastB 166 228 64 60 23 = 9611980 := by
  apply triRankFastB_of_chunk
  rw [show 228 + 1 = 80 + 149 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  rw [show 149 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_1]
  exact hTR_v4_2
private theorem hPK_v4_0 : pluckerChunk 228 64 60 23 292 60 31 cML_v4 rIL_v4 998 40 316 0 0 = (895251, 57311196) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 228 64 60 23 292 60 31 cML_v4 rIL_v4 998 40 276 895251 57311196 = (5119683, 360665717) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 228 64 60 23 292 60 31 cML_v4 rIL_v4 998 40 236 5119683 360665717 = (8804963, 744503077) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 228 64 60 23 292 60 31 cML_v4 rIL_v4 998 40 196 8804963 744503077 = (10893443, 1044241237) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 228 64 60 23 292 60 31 cML_v4 rIL_v4 998 40 156 10893443 1044241237 = (11450659, 1144629684) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 228 64 60 23 292 60 31 cML_v4 rIL_v4 998 40 116 11450659 1144629684 = (11451443, 1144802034) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 228 64 60 23 292 60 31 cML_v4 rIL_v4 998 40 76 11451443 1144802034 = (11451443, 1144802034) := by decide +kernel
private theorem hPK_v4_7 : pluckerChunk 228 64 60 23 292 60 31 cML_v4 rIL_v4 998 40 36 11451443 1144802034 = (11451443, 1144802034) := by decide +kernel
private theorem hPK_v4_8 : pluckerChunk 228 64 60 23 292 60 31 cML_v4 rIL_v4 998 36 0 11451443 1144802034 = (11451443, 1144802034) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 228 64 60 23 292 60 = (11451443, 1144802034) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 64 + 292 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_6]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_7]
  exact hPK_v4_8

theorem entry4_2901 : proved 2901 3349 sheet4 := by
  change skewCheck 2901 3349 20000000 23 ⟨166, 228, 64, 60, 23, 60, 652⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

def sheet20 : Device := ⟨⟨125, 171, 52, 52, 21, 73, 286⟩, 559, 1⟩

private def cML_z20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_z20 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_z20 : cFastB 52 52 21 223 52 52 = 704 := by decide +kernel
private theorem hsB_z20 : Nat.sqrt 704 = 26 := by decide +kernel
private theorem hML_z20 : buildCMid 52 52 21 223 (nmin (171 + 1) 52) 0 = cML_z20 := by decide +kernel
private theorem hRL_z20 : buildRInf 1 704 200 1 = rIL_z20 := by decide +kernel
private theorem hPK_z20_0 : pluckerChunk 171 52 52 21 223 1 26 cML_z20 rIL_z20 704 40 235 0 0 = (907151, 4550565) := by decide +kernel
private theorem hPK_z20_1 : pluckerChunk 171 52 52 21 223 1 26 cML_z20 rIL_z20 704 40 195 907151 4550565 = (4444609, 50154076) := by decide +kernel
private theorem hPK_z20_2 : pluckerChunk 171 52 52 21 223 1 26 cML_z20 rIL_z20 704 40 155 4444609 50154076 = (7328973, 171900565) := by decide +kernel
private theorem hPK_z20_3 : pluckerChunk 171 52 52 21 223 1 26 cML_z20 rIL_z20 704 40 115 7328973 171900565 = (9091853, 314779405) := by decide +kernel
private theorem hPK_z20_4 : pluckerChunk 171 52 52 21 223 1 26 cML_z20 rIL_z20 704 40 75 9091853 314779405 = (9751553, 392432354) := by decide +kernel
private theorem hPK_z20_5 : pluckerChunk 171 52 52 21 223 1 26 cML_z20 rIL_z20 704 40 35 9751553 392432354 = (9784498, 397341115) := by decide +kernel
private theorem hPK_z20_6 : pluckerChunk 171 52 52 21 223 1 26 cML_z20 rIL_z20 704 35 0 9784498 397341115 = (9784498, 397341115) := by decide +kernel
private theorem hPK_z20 : pluckerUGFast 171 52 52 21 223 1 = (9784498, 397341115) := by
  apply pluckerUGFast_of_chunk hMF_z20 hsB_z20 hML_z20 hRL_z20
  rw [show 52 + 223 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_z20_0]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_z20_1]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_z20_2]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_z20_3]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_z20_4]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_z20_5]
  exact hPK_z20_6
private def cML_v20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_v20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675]
private theorem hMF_v20 : cFastB 52 52 21 223 52 52 = 704 := by decide +kernel
private theorem hsB_v20 : Nat.sqrt 704 = 26 := by decide +kernel
private theorem hML_v20 : buildCMid 52 52 21 223 (nmin (171 + 1) 52) 0 = cML_v20 := by decide +kernel
private theorem hRL_v20 : buildRInf 73 704 200 1 = rIL_v20 := by decide +kernel
private theorem hTS_v20 : triStatsFast 171 52 52 21 = (102784, 10080048, 3404698) := by decide +kernel
private theorem hTR_v20_0 : triRankChunk 125 52 52 21 80 92 0 = 606385 := by decide +kernel
private theorem hTR_v20_1 : triRankChunk 125 52 52 21 80 12 606385 = 3700335 := by decide +kernel
private theorem hTR_v20_2 : triRankChunk 125 52 52 21 12 0 3700335 = 3742832 := by decide +kernel
private theorem hTR_v20 : triRankFastB 125 171 52 52 21 = 3742832 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_v20_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_v20_1]
  exact hTR_v20_2
private theorem hPK_v20_0 : pluckerChunk 171 52 52 21 223 73 26 cML_v20 rIL_v20 704 40 235 0 0 = (478751, 36890229) := by decide +kernel
private theorem hPK_v20_1 : pluckerChunk 171 52 52 21 223 73 26 cML_v20 rIL_v20 704 40 195 478751 36890229 = (1983893, 170434601) := by decide +kernel
private theorem hPK_v20_2 : pluckerChunk 171 52 52 21 223 73 26 cML_v20 rIL_v20 704 40 155 1983893 170434601 = (2517294, 235882561) := by decide +kernel
private theorem hPK_v20_3 : pluckerChunk 171 52 52 21 223 73 26 cML_v20 rIL_v20 704 40 115 2517294 235882561 = (2521862, 236603498) := by decide +kernel
private theorem hPK_v20_4 : pluckerChunk 171 52 52 21 223 73 26 cML_v20 rIL_v20 704 40 75 2521862 236603498 = (2521862, 236603498) := by decide +kernel
private theorem hPK_v20_5 : pluckerChunk 171 52 52 21 223 73 26 cML_v20 rIL_v20 704 40 35 2521862 236603498 = (2521862, 236603498) := by decide +kernel
private theorem hPK_v20_6 : pluckerChunk 171 52 52 21 223 73 26 cML_v20 rIL_v20 704 35 0 2521862 236603498 = (2521862, 236603498) := by decide +kernel
private theorem hPK_v20 : pluckerUGFast 171 52 52 21 223 73 = (2521862, 236603498) := by
  apply pluckerUGFast_of_chunk hMF_v20 hsB_v20 hML_v20 hRL_v20
  rw [show 52 + 223 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_v20_0]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_v20_1]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_v20_2]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_v20_3]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_v20_4]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_v20_5]
  exact hPK_v20_6

theorem entry20_2601 : proved 2601 2900 sheet20 := by
  change skewCheck 2601 2900 559 1 ⟨125, 171, 52, 52, 21, 73, 286⟩ = true
  exact skewCheck_of_vals hTS_v20 hTR_v20 hPK_z20 hPK_v20 (by decide +kernel)

def sheet36 : Device := ⟨⟨90, 123, 37, 37, 16, 15, 127⟩, 25000, 12⟩

private def cML_z36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 254, 269, 283, 296, 308, 319, 329, 338, 346, 353, 359, 364, 368, 371, 373]
private def rIL_z36 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366]
private theorem hMF_z36 : cFastB 37 37 16 160 37 37 = 374 := by decide +kernel
private theorem hsB_z36 : Nat.sqrt 374 = 19 := by decide +kernel
private theorem hML_z36 : buildCMid 37 37 16 160 (nmin (123 + 1) 37) 0 = cML_z36 := by decide +kernel
private theorem hRL_z36 : buildRInf 12 374 200 1 = rIL_z36 := by decide +kernel
private theorem hPK_z36_0 : pluckerChunk 123 37 37 16 160 12 19 cML_z36 rIL_z36 374 40 157 0 0 = (548042, 8884182) := by decide +kernel
private theorem hPK_z36_1 : pluckerChunk 123 37 37 16 160 12 19 cML_z36 rIL_z36 374 40 117 548042 8884182 = (1541611, 45959574) := by decide +kernel
private theorem hPK_z36_2 : pluckerChunk 123 37 37 16 160 12 19 cML_z36 rIL_z36 374 40 77 1541611 45959574 = (1937421, 75493113) := by decide +kernel
private theorem hPK_z36_3 : pluckerChunk 123 37 37 16 160 12 19 cML_z36 rIL_z36 374 40 37 1937421 75493113 = (1951032, 76931436) := by decide +kernel
private theorem hPK_z36_4 : pluckerChunk 123 37 37 16 160 12 19 cML_z36 rIL_z36 374 37 0 1951032 76931436 = (1951032, 76931436) := by decide +kernel
private theorem hPK_z36 : pluckerUGFast 123 37 37 16 160 12 = (1951032, 76931436) := by
  apply pluckerUGFast_of_chunk hMF_z36 hsB_z36 hML_z36 hRL_z36
  rw [show 37 + 160 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_z36_0]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_z36_1]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_z36_2]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_z36_3]
  exact hPK_z36_4
private def cML_v36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 254, 269, 283, 296, 308, 319, 329, 338, 346, 353, 359, 364, 368, 371, 373]
private def rIL_v36 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369]
private theorem hMF_v36 : cFastB 37 37 16 160 37 37 = 374 := by decide +kernel
private theorem hsB_v36 : Nat.sqrt 374 = 19 := by decide +kernel
private theorem hML_v36 : buildCMid 37 37 16 160 (nmin (123 + 1) 37) 0 = cML_v36 := by decide +kernel
private theorem hRL_v36 : buildRInf 15 374 200 1 = rIL_v36 := by decide +kernel
private theorem hTS_v36 : triStatsFast 123 37 37 16 = (39457, 2779568, 935493) := by decide +kernel
private theorem hTR_v36_0 : triRankChunk 90 37 37 16 80 44 0 = 463359 := by decide +kernel
private theorem hTR_v36_1 : triRankChunk 90 37 37 16 44 0 463359 = 1040441 := by decide +kernel
private theorem hTR_v36 : triRankFastB 90 123 37 37 16 = 1040441 := by
  apply triRankFastB_of_chunk
  rw [show 123 + 1 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_v36_0]
  exact hTR_v36_1
private theorem hPK_v36_0 : pluckerChunk 123 37 37 16 160 15 19 cML_v36 rIL_v36 374 40 157 0 0 = (530368, 10196572) := by decide +kernel
private theorem hPK_v36_1 : pluckerChunk 123 37 37 16 160 15 19 cML_v36 rIL_v36 374 40 117 530368 10196572 = (1473520, 48502231) := by decide +kernel
private theorem hPK_v36_2 : pluckerChunk 123 37 37 16 160 15 19 cML_v36 rIL_v36 374 40 77 1473520 48502231 = (1819576, 75315006) := by decide +kernel
private theorem hPK_v36_3 : pluckerChunk 123 37 37 16 160 15 19 cML_v36 rIL_v36 374 40 37 1819576 75315006 = (1825546, 75966508) := by decide +kernel
private theorem hPK_v36_4 : pluckerChunk 123 37 37 16 160 15 19 cML_v36 rIL_v36 374 37 0 1825546 75966508 = (1825546, 75966508) := by decide +kernel
private theorem hPK_v36 : pluckerUGFast 123 37 37 16 160 15 = (1825546, 75966508) := by
  apply pluckerUGFast_of_chunk hMF_v36 hsB_v36 hML_v36 hRL_v36
  rw [show 37 + 160 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_v36_0]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_v36_1]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_v36_2]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_v36_3]
  exact hPK_v36_4

theorem entry36_3001 : proved 3001 3349 sheet36 := by
  change skewCheck 3001 3349 25000 12 ⟨90, 123, 37, 37, 16, 15, 127⟩ = true
  exact skewCheck_of_vals hTS_v36 hTR_v36 hPK_z36 hPK_v36 (by decide +kernel)

def sheet52 : Device := ⟨⟨79, 108, 32, 32, 13, 9, 99⟩, 25000, 10⟩

private def cML_z52 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_z52 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276]
private theorem hMF_z52 : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem hsB_z52 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_z52 : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_z52 := by decide +kernel
private theorem hRL_z52 : buildRInf 10 280 200 1 = rIL_z52 := by decide +kernel
private theorem hPK_z52_0 : pluckerChunk 108 32 32 13 140 10 16 cML_z52 rIL_z52 280 40 132 0 0 = (430483, 6522748) := by decide +kernel
private theorem hPK_z52_1 : pluckerChunk 108 32 32 13 140 10 16 cML_z52 rIL_z52 280 40 92 430483 6522748 = (1006238, 29109905) := by decide +kernel
private theorem hPK_z52_2 : pluckerChunk 108 32 32 13 140 10 16 cML_z52 rIL_z52 280 40 52 1006238 29109905 = (1147924, 39495727) := by decide +kernel
private theorem hPK_z52_3 : pluckerChunk 108 32 32 13 140 10 16 cML_z52 rIL_z52 280 40 12 1147924 39495727 = (1147924, 39495727) := by decide +kernel
private theorem hPK_z52_4 : pluckerChunk 108 32 32 13 140 10 16 cML_z52 rIL_z52 280 12 0 1147924 39495727 = (1147924, 39495727) := by decide +kernel
private theorem hPK_z52 : pluckerUGFast 108 32 32 13 140 10 = (1147924, 39495727) := by
  apply pluckerUGFast_of_chunk hMF_z52 hsB_z52 hML_z52 hRL_z52
  rw [show 32 + 140 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_z52_0]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_z52_1]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_z52_2]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_z52_3]
  exact hPK_z52_4
private def cML_v52 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_v52 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265]
private theorem hMF_v52 : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem hsB_v52 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_v52 : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_v52 := by decide +kernel
private theorem hRL_v52 : buildRInf 9 280 200 1 = rIL_v52 := by decide +kernel
private theorem hTS_v52 : triStatsFast 108 32 32 13 = (26040, 1607550, 529725) := by decide +kernel
private theorem hTR_v52_0 : triRankChunk 79 32 32 13 80 29 0 = 390136 := by decide +kernel
private theorem hTR_v52_1 : triRankChunk 79 32 32 13 29 0 390136 = 605041 := by decide +kernel
private theorem hTR_v52 : triRankFastB 79 108 32 32 13 = 605041 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_v52_0]
  exact hTR_v52_1
private theorem hPK_v52_0 : pluckerChunk 108 32 32 13 140 9 16 cML_v52 rIL_v52 280 40 132 0 0 = (436072, 6154293) := by decide +kernel
private theorem hPK_v52_1 : pluckerChunk 108 32 32 13 140 9 16 cML_v52 rIL_v52 280 40 92 436072 6154293 = (1025657, 28577960) := by decide +kernel
private theorem hPK_v52_2 : pluckerChunk 108 32 32 13 140 9 16 cML_v52 rIL_v52 280 40 52 1025657 28577960 = (1178697, 39660464) := by decide +kernel
private theorem hPK_v52_3 : pluckerChunk 108 32 32 13 140 9 16 cML_v52 rIL_v52 280 40 12 1178697 39660464 = (1178697, 39660464) := by decide +kernel
private theorem hPK_v52_4 : pluckerChunk 108 32 32 13 140 9 16 cML_v52 rIL_v52 280 12 0 1178697 39660464 = (1178697, 39660464) := by decide +kernel
private theorem hPK_v52 : pluckerUGFast 108 32 32 13 140 9 = (1178697, 39660464) := by
  apply pluckerUGFast_of_chunk hMF_v52 hsB_v52 hML_v52 hRL_v52
  rw [show 32 + 140 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_v52_0]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_v52_1]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_v52_2]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_v52_3]
  exact hPK_v52_4

theorem entry52_3201 : proved 3201 3349 sheet52 := by
  change skewCheck 3201 3349 25000 10 ⟨79, 108, 32, 32, 13, 9, 99⟩ = true
  exact skewCheck_of_vals hTS_v52 hTR_v52 hPK_z52 hPK_v52 (by decide +kernel)

def sheet68 : Device := ⟨⟨59, 81, 23, 23, 8, 15, 239⟩, 265, 0⟩

private def cML_z68 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_z68 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132]
private theorem hMF_z68 : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem hsB_z68 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem hML_z68 : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_z68 := by decide +kernel
private theorem hRL_z68 : buildRInf 0 144 200 1 = rIL_z68 := by decide +kernel
private theorem hPK_z68_0 : pluckerChunk 81 23 23 8 104 0 12 cML_z68 rIL_z68 144 40 87 0 0 = (237927, 1463873) := by decide +kernel
private theorem hPK_z68_1 : pluckerChunk 81 23 23 8 104 0 12 cML_z68 rIL_z68 144 40 47 237927 1463873 = (445336, 7840316) := by decide +kernel
private theorem hPK_z68_2 : pluckerChunk 81 23 23 8 104 0 12 cML_z68 rIL_z68 144 40 7 445336 7840316 = (466072, 9100510) := by decide +kernel
private theorem hPK_z68_3 : pluckerChunk 81 23 23 8 104 0 12 cML_z68 rIL_z68 144 7 0 466072 9100510 = (466072, 9100510) := by decide +kernel
private theorem hPK_z68 : pluckerUGFast 81 23 23 8 104 0 = (466072, 9100510) := by
  apply pluckerUGFast_of_chunk hMF_z68 hsB_z68 hML_z68 hRL_z68
  rw [show 23 + 104 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_z68_0]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_z68_1]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_z68_2]
  exact hPK_z68_3
private def cML_v68 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_v68 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127]
private theorem hMF_v68 : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem hsB_v68 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem hML_v68 : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_v68 := by decide +kernel
private theorem hRL_v68 : buildRInf 15 144 200 1 = rIL_v68 := by decide +kernel
private theorem hTS_v68 : triStatsFast 81 23 23 8 = (10152, 467520, 144876) := by decide +kernel
private theorem hTR_v68_0 : triRankChunk 59 23 23 8 80 2 0 = 177067 := by decide +kernel
private theorem hTR_v68_1 : triRankChunk 59 23 23 8 2 0 177067 = 177300 := by decide +kernel
private theorem hTR_v68 : triRankFastB 59 81 23 23 8 = 177300 := by
  apply triRankFastB_of_chunk
  rw [show 81 + 1 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_v68_0]
  exact hTR_v68_1
private theorem hPK_v68_0 : pluckerChunk 81 23 23 8 104 15 12 cML_v68 rIL_v68 144 40 87 0 0 = (174472, 4021043) := by decide +kernel
private theorem hPK_v68_1 : pluckerChunk 81 23 23 8 104 15 12 cML_v68 rIL_v68 144 40 47 174472 4021043 = (264553, 8316519) := by decide +kernel
private theorem hPK_v68_2 : pluckerChunk 81 23 23 8 104 15 12 cML_v68 rIL_v68 144 40 7 264553 8316519 = (264553, 8316519) := by decide +kernel
private theorem hPK_v68_3 : pluckerChunk 81 23 23 8 104 15 12 cML_v68 rIL_v68 144 7 0 264553 8316519 = (264553, 8316519) := by decide +kernel
private theorem hPK_v68 : pluckerUGFast 81 23 23 8 104 15 = (264553, 8316519) := by
  apply pluckerUGFast_of_chunk hMF_v68 hsB_v68 hML_v68 hRL_v68
  rw [show 23 + 104 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_v68_0]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_v68_1]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_v68_2]
  exact hPK_v68_3

theorem entry68_2601 : proved 2601 2900 sheet68 := by
  change skewCheck 2601 2900 265 0 ⟨59, 81, 23, 23, 8, 15, 239⟩ = true
  exact skewCheck_of_vals hTS_v68 hTR_v68 hPK_z68 hPK_v68 (by decide +kernel)

def sheet84 : Device := ⟨⟨50, 69, 19, 19, 6, 2, 140⟩, 8500000, 6⟩

private def cML_z84 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 83, 88, 92, 95, 97]
private def rIL_z84 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93]
private theorem hMF_z84 : cFastB 19 19 6 88 19 19 = 98 := by decide +kernel
private theorem hsB_z84 : Nat.sqrt 98 = 9 := by decide +kernel
private theorem hML_z84 : buildCMid 19 19 6 88 (nmin (69 + 1) 19) 0 = cML_z84 := by decide +kernel
private theorem hRL_z84 : buildRInf 6 98 200 1 = rIL_z84 := by decide +kernel
private theorem hPK_z84_0 : pluckerChunk 69 19 19 6 88 6 9 cML_z84 rIL_z84 98 40 67 0 0 = (123200, 1886844) := by decide +kernel
private theorem hPK_z84_1 : pluckerChunk 69 19 19 6 88 6 9 cML_z84 rIL_z84 98 40 27 123200 1886844 = (170311, 3793114) := by decide +kernel
private theorem hPK_z84_2 : pluckerChunk 69 19 19 6 88 6 9 cML_z84 rIL_z84 98 27 0 170311 3793114 = (170311, 3793114) := by decide +kernel
private theorem hPK_z84 : pluckerUGFast 69 19 19 6 88 6 = (170311, 3793114) := by
  apply pluckerUGFast_of_chunk hMF_z84 hsB_z84 hML_z84 hRL_z84
  rw [show 19 + 88 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_z84_0]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_z84_1]
  exact hPK_z84_2
private def cML_v84 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 83, 88, 92, 95, 97]
private def rIL_v84 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91]
private theorem hMF_v84 : cFastB 19 19 6 88 19 19 = 98 := by decide +kernel
private theorem hsB_v84 : Nat.sqrt 98 = 9 := by decide +kernel
private theorem hML_v84 : buildCMid 19 19 6 88 (nmin (69 + 1) 19) 0 = cML_v84 := by decide +kernel
private theorem hRL_v84 : buildRInf 2 98 200 1 = rIL_v84 := by decide +kernel
private theorem hTS_v84 : triStatsFast 69 19 19 6 = (5929, 231721, 68740) := by decide +kernel
private theorem hTR_v84_0 : triRankChunk 50 19 19 6 70 0 0 = 87906 := by decide +kernel
private theorem hTR_v84 : triRankFastB 50 69 19 19 6 = 87906 := by
  apply triRankFastB_of_chunk
  exact hTR_v84_0
private theorem hPK_v84_0 : pluckerChunk 69 19 19 6 88 2 9 cML_v84 rIL_v84 98 40 67 0 0 = (137194, 1441769) := by decide +kernel
private theorem hPK_v84_1 : pluckerChunk 69 19 19 6 88 2 9 cML_v84 rIL_v84 98 40 27 137194 1441769 = (203964, 3872741) := by decide +kernel
private theorem hPK_v84_2 : pluckerChunk 69 19 19 6 88 2 9 cML_v84 rIL_v84 98 27 0 203964 3872741 = (203995, 3874803) := by decide +kernel
private theorem hPK_v84 : pluckerUGFast 69 19 19 6 88 2 = (203995, 3874803) := by
  apply pluckerUGFast_of_chunk hMF_v84 hsB_v84 hML_v84 hRL_v84
  rw [show 19 + 88 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_v84_0]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_v84_1]
  exact hPK_v84_2

theorem entry84_2901 : proved 2901 3349 sheet84 := by
  change skewCheck 2901 3349 8500000 6 ⟨50, 69, 19, 19, 6, 2, 140⟩ = true
  exact skewCheck_of_vals hTS_v84 hTR_v84 hPK_z84 hPK_v84 (by decide +kernel)

def sheet100 : Device := ⟨⟨44, 60, 17, 17, 7, 2, 120⟩, 25000, 5⟩

private def cML_z100 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_z100 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87]
private theorem hMF_z100 : cFastB 17 17 7 77 17 17 = 88 := by decide +kernel
private theorem hsB_z100 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_z100 : buildCMid 17 17 7 77 (nmin (60 + 1) 17) 0 = cML_z100 := by decide +kernel
private theorem hRL_z100 : buildRInf 5 88 200 1 = rIL_z100 := by decide +kernel
private theorem hPK_z100_0 : pluckerChunk 60 17 17 7 77 5 9 cML_z100 rIL_z100 88 40 54 0 0 = (94054, 1369150) := by decide +kernel
private theorem hPK_z100_1 : pluckerChunk 60 17 17 7 77 5 9 cML_z100 rIL_z100 88 40 14 94054 1369150 = (116853, 2234826) := by decide +kernel
private theorem hPK_z100_2 : pluckerChunk 60 17 17 7 77 5 9 cML_z100 rIL_z100 88 14 0 116853 2234826 = (116853, 2234826) := by decide +kernel
private theorem hPK_z100 : pluckerUGFast 60 17 17 7 77 5 = (116853, 2234826) := by
  apply pluckerUGFast_of_chunk hMF_z100 hsB_z100 hML_z100 hRL_z100
  rw [show 17 + 77 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_z100_0]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_z100_1]
  exact hPK_z100_2
private def cML_v100 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_v100 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem hMF_v100 : cFastB 17 17 7 77 17 17 = 88 := by decide +kernel
private theorem hsB_v100 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_v100 : buildCMid 17 17 7 77 (nmin (60 + 1) 17) 0 = cML_v100 := by decide +kernel
private theorem hRL_v100 : buildRInf 2 88 200 1 = rIL_v100 := by decide +kernel
private theorem hTS_v100 : triStatsFast 60 17 17 7 = (4620, 157564, 49688) := by decide +kernel
private theorem hTR_v100_0 : triRankChunk 44 17 17 7 61 0 0 = 60956 := by decide +kernel
private theorem hTR_v100 : triRankFastB 44 60 17 17 7 = 60956 := by
  apply triRankFastB_of_chunk
  exact hTR_v100_0
private theorem hPK_v100_0 : pluckerChunk 60 17 17 7 77 2 9 cML_v100 rIL_v100 88 40 54 0 0 = (104184, 1135199) := by decide +kernel
private theorem hPK_v100_1 : pluckerChunk 60 17 17 7 77 2 9 cML_v100 rIL_v100 88 40 14 104184 1135199 = (137070, 2280359) := by decide +kernel
private theorem hPK_v100_2 : pluckerChunk 60 17 17 7 77 2 9 cML_v100 rIL_v100 88 14 0 137070 2280359 = (137070, 2280359) := by decide +kernel
private theorem hPK_v100 : pluckerUGFast 60 17 17 7 77 2 = (137070, 2280359) := by
  apply pluckerUGFast_of_chunk hMF_v100 hsB_v100 hML_v100 hRL_v100
  rw [show 17 + 77 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_v100_0]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_v100_1]
  exact hPK_v100_2

theorem entry100_3001 : proved 3001 3349 sheet100 := by
  change skewCheck 3001 3349 25000 5 ⟨44, 60, 17, 17, 7, 2, 120⟩ = true
  exact skewCheck_of_vals hTS_v100 hTR_v100 hPK_z100 hPK_v100 (by decide +kernel)

def sheet116 : Device := ⟨⟨32, 44, 12, 12, 5, 1, 95⟩, 95, 0⟩

private def cML_z116 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_z116 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_z116 : cFastB 12 12 5 56 12 12 = 48 := by decide +kernel
private theorem hsB_z116 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem hML_z116 : buildCMid 12 12 5 56 (nmin (44 + 1) 12) 0 = cML_z116 := by decide +kernel
private theorem hRL_z116 : buildRInf 0 48 200 1 = rIL_z116 := by decide +kernel
private theorem hPK_z116_0 : pluckerChunk 44 12 12 5 56 0 6 cML_z116 rIL_z116 48 40 28 0 0 = (42743, 392643) := by decide +kernel
private theorem hPK_z116_1 : pluckerChunk 44 12 12 5 56 0 6 cML_z116 rIL_z116 48 28 0 42743 392643 = (46604, 512957) := by decide +kernel
private theorem hPK_z116 : pluckerUGFast 44 12 12 5 56 0 = (46604, 512957) := by
  apply pluckerUGFast_of_chunk hMF_z116 hsB_z116 hML_z116 hRL_z116
  rw [show 12 + 56 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_z116_0]
  exact hPK_z116_1
private def cML_v116 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_v116 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46]
private theorem hMF_v116 : cFastB 12 12 5 56 12 12 = 48 := by decide +kernel
private theorem hsB_v116 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem hML_v116 : buildCMid 12 12 5 56 (nmin (44 + 1) 12) 0 = cML_v116 := by decide +kernel
private theorem hRL_v116 : buildRInf 1 48 200 1 = rIL_v116 := by decide +kernel
private theorem hTS_v116 : triStatsFast 44 12 12 5 = (1872, 46604, 14155) := by decide +kernel
private theorem hTR_v116_0 : triRankChunk 32 12 12 5 45 0 0 = 18003 := by decide +kernel
private theorem hTR_v116 : triRankFastB 32 44 12 12 5 = 18003 := by
  apply triRankFastB_of_chunk
  exact hTR_v116_0
private theorem hPK_v116_0 : pluckerChunk 44 12 12 5 56 1 6 cML_v116 rIL_v116 48 40 28 0 0 = (39773, 424879) := by decide +kernel
private theorem hPK_v116_1 : pluckerChunk 44 12 12 5 56 1 6 cML_v116 rIL_v116 48 28 0 39773 424879 = (42374, 510185) := by decide +kernel
private theorem hPK_v116 : pluckerUGFast 44 12 12 5 56 1 = (42374, 510185) := by
  apply pluckerUGFast_of_chunk hMF_v116 hsB_v116 hML_v116 hRL_v116
  rw [show 12 + 56 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_v116_0]
  exact hPK_v116_1

theorem entry116_3201 : proved 3201 3349 sheet116 := by
  change skewCheck 3201 3349 95 0 ⟨32, 44, 12, 12, 5, 1, 95⟩ = true
  exact skewCheck_of_vals hTS_v116 hTR_v116 hPK_z116 hPK_v116 (by decide +kernel)


end Koala7039.Projection.Cases
