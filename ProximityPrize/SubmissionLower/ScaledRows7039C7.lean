import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet7 : Device := ⟨⟨157, 216, 60, 56, 21, 56, 743⟩, 20000000, 21⟩

private def cML_z7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 517, 539, 561, 583, 605, 627, 649, 670, 690, 709, 727, 744, 760, 775, 789, 802, 814, 825, 835, 844, 852, 859, 865]
private def rIL_z7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828, 867]
private theorem hMF_z7 : cFastB 60 56 21 276 56 60 = 870 := by decide +kernel
private theorem hsB_z7 : Nat.sqrt 870 = 29 := by decide +kernel
private theorem hML_z7 : buildCMid 60 56 21 276 (nmin (216 + 1) 56) 0 = cML_z7 := by decide +kernel
private theorem hRL_z7 : buildRInf 21 870 200 1 = rIL_z7 := by decide +kernel
private theorem hPK_z7_0 : pluckerChunk 216 60 56 21 276 21 29 cML_z7 rIL_z7 870 40 296 0 0 = (1055901, 26408310) := by decide +kernel
private theorem hPK_z7_1 : pluckerChunk 216 60 56 21 276 21 29 cML_z7 rIL_z7 870 40 256 1055901 26408310 = (5758932, 187240527) := by decide +kernel
private theorem hPK_z7_2 : pluckerChunk 216 60 56 21 276 21 29 cML_z7 rIL_z7 870 40 216 5758932 187240527 = (9871172, 468606807) := by decide +kernel
private theorem hPK_z7_3 : pluckerChunk 216 60 56 21 276 21 29 cML_z7 rIL_z7 870 40 176 9871172 468606807 = (12591412, 762520287) := by decide +kernel
private theorem hPK_z7_4 : pluckerChunk 216 60 56 21 276 21 29 cML_z7 rIL_z7 870 40 136 12591412 762520287 = (13919691, 957626256) := by decide +kernel
private theorem hPK_z7_5 : pluckerChunk 216 60 56 21 276 21 29 cML_z7 rIL_z7 870 40 96 13919691 957626256 = (14094759, 989343293) := by decide +kernel
private theorem hPK_z7_6 : pluckerChunk 216 60 56 21 276 21 29 cML_z7 rIL_z7 870 40 56 14094759 989343293 = (14094759, 989343293) := by decide +kernel
private theorem hPK_z7_7 : pluckerChunk 216 60 56 21 276 21 29 cML_z7 rIL_z7 870 40 16 14094759 989343293 = (14094759, 989343293) := by decide +kernel
private theorem hPK_z7_8 : pluckerChunk 216 60 56 21 276 21 29 cML_z7 rIL_z7 870 16 0 14094759 989343293 = (14094759, 989343293) := by decide +kernel
private theorem hPK_z7 : pluckerUGFast 216 60 56 21 276 21 = (14094759, 989343293) := by
  apply pluckerUGFast_of_chunk hMF_z7 hsB_z7 hML_z7 hRL_z7
  rw [show 60 + 276 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_0]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_1]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_2]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_3]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_4]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_5]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_6]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_7]
  exact hPK_z7_8
private def cML_v7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 517, 539, 561, 583, 605, 627, 649, 670, 690, 709, 727, 744, 760, 775, 789, 802, 814, 825, 835, 844, 852, 859, 865]
private def rIL_v7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem hMF_v7 : cFastB 60 56 21 276 56 60 = 870 := by decide +kernel
private theorem hsB_v7 : Nat.sqrt 870 = 29 := by decide +kernel
private theorem hML_v7 : buildCMid 60 56 21 276 (nmin (216 + 1) 56) 0 = cML_v7 := by decide +kernel
private theorem hRL_v7 : buildRInf 56 870 200 1 = rIL_v7 := by decide +kernel
private theorem hTS_v7 : triStatsFast 216 60 56 21 = (162970, 19946715, 6087018) := by decide +kernel
private theorem hTR_v7_0 : triRankChunk 157 60 56 21 80 137 0 = 491154 := by decide +kernel
private theorem hTR_v7_1 : triRankChunk 157 60 56 21 80 57 491154 = 4740684 := by decide +kernel
private theorem hTR_v7_2 : triRankChunk 157 60 56 21 57 0 4740684 = 7526659 := by decide +kernel
private theorem hTR_v7 : triRankFastB 157 216 60 56 21 = 7526659 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_v7_0]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_v7_1]
  exact hTR_v7_2
private theorem hPK_v7_0 : pluckerChunk 216 60 56 21 276 56 29 cML_v7 rIL_v7 870 40 296 0 0 = (847651, 50875480) := by decide +kernel
private theorem hPK_v7_1 : pluckerChunk 216 60 56 21 276 56 29 cML_v7 rIL_v7 870 40 256 847651 50875480 = (4480438, 302931150) := by decide +kernel
private theorem hPK_v7_2 : pluckerChunk 216 60 56 21 276 56 29 cML_v7 rIL_v7 870 40 216 4480438 302931150 = (7358318, 601160190) := by decide +kernel
private theorem hPK_v7_3 : pluckerChunk 216 60 56 21 276 56 29 cML_v7 rIL_v7 870 40 176 7358318 601160190 = (8844198, 813187549) := by decide +kernel
private theorem hPK_v7_4 : pluckerChunk 216 60 56 21 276 56 29 cML_v7 rIL_v7 870 40 136 8844198 813187549 = (9096257, 857917768) := by decide +kernel
private theorem hPK_v7_5 : pluckerChunk 216 60 56 21 276 56 29 cML_v7 rIL_v7 870 40 96 9096257 857917768 = (9096257, 857917768) := by decide +kernel
private theorem hPK_v7_6 : pluckerChunk 216 60 56 21 276 56 29 cML_v7 rIL_v7 870 40 56 9096257 857917768 = (9096257, 857917768) := by decide +kernel
private theorem hPK_v7_7 : pluckerChunk 216 60 56 21 276 56 29 cML_v7 rIL_v7 870 40 16 9096257 857917768 = (9096257, 857917768) := by decide +kernel
private theorem hPK_v7_8 : pluckerChunk 216 60 56 21 276 56 29 cML_v7 rIL_v7 870 16 0 9096257 857917768 = (9096257, 857917768) := by decide +kernel
private theorem hPK_v7 : pluckerUGFast 216 60 56 21 276 56 = (9096257, 857917768) := by
  apply pluckerUGFast_of_chunk hMF_v7 hsB_v7 hML_v7 hRL_v7
  rw [show 60 + 276 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_0]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_1]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_2]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_3]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_4]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_5]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_6]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_7]
  exact hPK_v7_8

theorem entry7_3001 : proved 3001 3322 sheet7 := by
  change skewCheck 3001 3322 20000000 21 ⟨157, 216, 60, 56, 21, 56, 743⟩ = true
  exact skewCheck_of_vals hTS_v7 hTR_v7 hPK_z7 hPK_v7 (by decide +kernel)

def sheet23 : Device := ⟨⟨116, 159, 46, 46, 19, 32, 348⟩, 8500000, 15⟩

private def cML_z23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 389, 407, 424, 440, 455, 469, 482, 494, 505, 515, 524, 532, 539, 545, 550, 554, 557, 559]
private def rIL_z23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540]
private theorem hMF_z23 : cFastB 46 46 19 205 46 46 = 560 := by decide +kernel
private theorem hsB_z23 : Nat.sqrt 560 = 23 := by decide +kernel
private theorem hML_z23 : buildCMid 46 46 19 205 (nmin (159 + 1) 46) 0 = cML_z23 := by decide +kernel
private theorem hRL_z23 : buildRInf 15 560 200 1 = rIL_z23 := by decide +kernel
private theorem hPK_z23_0 : pluckerChunk 159 46 46 19 205 15 23 cML_z23 rIL_z23 560 40 211 0 0 = (752451, 14315565) := by decide +kernel
private theorem hPK_z23_1 : pluckerChunk 159 46 46 19 205 15 23 cML_z23 rIL_z23 560 40 171 752451 14315565 = (2999471, 90911537) := by decide +kernel
private theorem hPK_z23_2 : pluckerChunk 159 46 46 19 205 15 23 cML_z23 rIL_z23 560 40 131 2999471 90911537 = (4407271, 192856137) := by decide +kernel
private theorem hPK_z23_3 : pluckerChunk 159 46 46 19 205 15 23 cML_z23 rIL_z23 560 40 91 4407271 192856137 = (4923167, 249345672) := by decide +kernel
private theorem hPK_z23_4 : pluckerChunk 159 46 46 19 205 15 23 cML_z23 rIL_z23 560 40 51 4923167 249345672 = (4935326, 251073429) := by decide +kernel
private theorem hPK_z23_5 : pluckerChunk 159 46 46 19 205 15 23 cML_z23 rIL_z23 560 40 11 4935326 251073429 = (4935326, 251073429) := by decide +kernel
private theorem hPK_z23_6 : pluckerChunk 159 46 46 19 205 15 23 cML_z23 rIL_z23 560 11 0 4935326 251073429 = (4935326, 251073429) := by decide +kernel
private theorem hPK_z23 : pluckerUGFast 159 46 46 19 205 15 = (4935326, 251073429) := by
  apply pluckerUGFast_of_chunk hMF_z23 hsB_z23 hML_z23 hRL_z23
  rw [show 46 + 205 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_z23_0]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_z23_1]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_z23_2]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_z23_3]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z23_4]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z23_5]
  exact hPK_z23_6
private def cML_v23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 389, 407, 424, 440, 455, 469, 482, 494, 505, 515, 524, 532, 539, 545, 550, 554, 557, 559]
private def rIL_v23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547]
private theorem hMF_v23 : cFastB 46 46 19 205 46 46 = 560 := by decide +kernel
private theorem hsB_v23 : Nat.sqrt 560 = 23 := by decide +kernel
private theorem hML_v23 : buildCMid 46 46 19 205 (nmin (159 + 1) 46) 0 = cML_v23 := by decide +kernel
private theorem hRL_v23 : buildRInf 32 560 200 1 = rIL_v23 := by decide +kernel
private theorem hTS_v23 : triStatsFast 159 46 46 19 = (76720, 6953940, 2256030) := by decide +kernel
private theorem hTR_v23_0 : triRankChunk 116 46 46 19 80 80 0 = 506985 := by decide +kernel
private theorem hTR_v23_1 : triRankChunk 116 46 46 19 80 0 506985 = 2609596 := by decide +kernel
private theorem hTR_v23 : triRankFastB 116 159 46 46 19 = 2609596 := by
  apply triRankFastB_of_chunk
  rw [show 159 + 1 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_v23_0]
  exact hTR_v23_1
private theorem hPK_v23_0 : pluckerChunk 159 46 46 19 205 32 23 cML_v23 rIL_v23 560 40 211 0 0 = (651301, 23468569) := by decide +kernel
private theorem hPK_v23_1 : pluckerChunk 159 46 46 19 205 32 23 cML_v23 rIL_v23 560 40 171 651301 23468569 = (2513966, 119166271) := by decide +kernel
private theorem hPK_v23_2 : pluckerChunk 159 46 46 19 205 32 23 cML_v23 rIL_v23 560 40 131 2513966 119166271 = (3526726, 209774551) := by decide +kernel
private theorem hPK_v23_3 : pluckerChunk 159 46 46 19 205 32 23 cML_v23 rIL_v23 560 40 91 3526726 209774551 = (3716307, 233127004) := by decide +kernel
private theorem hPK_v23_4 : pluckerChunk 159 46 46 19 205 32 23 cML_v23 rIL_v23 560 40 51 3716307 233127004 = (3716307, 233127004) := by decide +kernel
private theorem hPK_v23_5 : pluckerChunk 159 46 46 19 205 32 23 cML_v23 rIL_v23 560 40 11 3716307 233127004 = (3716307, 233127004) := by decide +kernel
private theorem hPK_v23_6 : pluckerChunk 159 46 46 19 205 32 23 cML_v23 rIL_v23 560 11 0 3716307 233127004 = (3716307, 233127004) := by decide +kernel
private theorem hPK_v23 : pluckerUGFast 159 46 46 19 205 32 = (3716307, 233127004) := by
  apply pluckerUGFast_of_chunk hMF_v23 hsB_v23 hML_v23 hRL_v23
  rw [show 46 + 205 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_v23_0]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_v23_1]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_v23_2]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_v23_3]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v23_4]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v23_5]
  exact hPK_v23_6

theorem entry23_2031 : proved 2031 2600 sheet23 := by
  change skewCheck 2031 2600 8500000 15 ⟨116, 159, 46, 46, 19, 32, 348⟩ = true
  exact skewCheck_of_vals hTS_v23 hTR_v23 hPK_z23 hPK_v23 (by decide +kernel)

def sheet39 : Device := ⟨⟨89, 122, 34, 34, 13, 23, 376⟩, 8500000, 11⟩

private def cML_z39 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_z39 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286]
private theorem hMF_z39 : cFastB 34 34 13 156 34 34 = 308 := by decide +kernel
private theorem hsB_z39 : Nat.sqrt 308 = 17 := by decide +kernel
private theorem hML_z39 : buildCMid 34 34 13 156 (nmin (122 + 1) 34) 0 = cML_z39 := by decide +kernel
private theorem hRL_z39 : buildRInf 11 308 200 1 = rIL_z39 := by decide +kernel
private theorem hPK_z39_0 : pluckerChunk 122 34 34 13 156 11 17 cML_z39 rIL_z39 308 40 150 0 0 = (516961, 8159811) := by decide +kernel
private theorem hPK_z39_1 : pluckerChunk 122 34 34 13 156 11 17 cML_z39 rIL_z39 308 40 110 516961 8159811 = (1317306, 39539443) := by decide +kernel
private theorem hPK_z39_2 : pluckerChunk 122 34 34 13 156 11 17 cML_z39 rIL_z39 308 40 70 1317306 39539443 = (1625276, 63036338) := by decide +kernel
private theorem hPK_z39_3 : pluckerChunk 122 34 34 13 156 11 17 cML_z39 rIL_z39 308 40 30 1625276 63036338 = (1632863, 63850052) := by decide +kernel
private theorem hPK_z39_4 : pluckerChunk 122 34 34 13 156 11 17 cML_z39 rIL_z39 308 30 0 1632863 63850052 = (1632863, 63850052) := by decide +kernel
private theorem hPK_z39 : pluckerUGFast 122 34 34 13 156 11 = (1632863, 63850052) := by
  apply pluckerUGFast_of_chunk hMF_z39 hsB_z39 hML_z39 hRL_z39
  rw [show 34 + 156 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_z39_0]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_z39_1]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_z39_2]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_z39_3]
  exact hPK_z39_4
private def cML_v39 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_v39 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300]
private theorem hMF_v39 : cFastB 34 34 13 156 34 34 = 308 := by decide +kernel
private theorem hsB_v39 : Nat.sqrt 308 = 17 := by decide +kernel
private theorem hML_v39 : buildCMid 34 34 13 156 (nmin (122 + 1) 34) 0 = cML_v39 := by decide +kernel
private theorem hRL_v39 : buildRInf 23 308 200 1 = rIL_v39 := by decide +kernel
private theorem hTS_v39 : triStatsFast 122 34 34 13 = (32648, 2260335, 701596) := by decide +kernel
private theorem hTR_v39_0 : triRankChunk 89 34 34 13 80 43 0 = 374577 := by decide +kernel
private theorem hTR_v39_1 : triRankChunk 89 34 34 13 43 0 374577 = 859754 := by decide +kernel
private theorem hTR_v39 : triRankFastB 89 122 34 34 13 = 859754 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 80 + 43 by decide, triRankChunk_add, Nat.zero_add, hTR_v39_0]
  exact hTR_v39_1
private theorem hPK_v39_0 : pluckerChunk 122 34 34 13 156 23 17 cML_v39 rIL_v39 308 40 150 0 0 = (450080, 12538781) := by decide +kernel
private theorem hPK_v39_1 : pluckerChunk 122 34 34 13 156 23 17 cML_v39 rIL_v39 308 40 110 450080 12538781 = (1096920, 45707461) := by decide +kernel
private theorem hPK_v39_2 : pluckerChunk 122 34 34 13 156 23 17 cML_v39 rIL_v39 308 40 70 1096920 45707461 = (1263115, 59959610) := by decide +kernel
private theorem hPK_v39_3 : pluckerChunk 122 34 34 13 156 23 17 cML_v39 rIL_v39 308 40 30 1263115 59959610 = (1263115, 59959610) := by decide +kernel
private theorem hPK_v39_4 : pluckerChunk 122 34 34 13 156 23 17 cML_v39 rIL_v39 308 30 0 1263115 59959610 = (1263115, 59959610) := by decide +kernel
private theorem hPK_v39 : pluckerUGFast 122 34 34 13 156 23 = (1263115, 59959610) := by
  apply pluckerUGFast_of_chunk hMF_v39 hsB_v39 hML_v39 hRL_v39
  rw [show 34 + 156 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_v39_0]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_v39_1]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_v39_2]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_v39_3]
  exact hPK_v39_4

theorem entry39_2901 : proved 2901 3322 sheet39 := by
  change skewCheck 2901 3322 8500000 11 ⟨89, 122, 34, 34, 13, 23, 376⟩ = true
  exact skewCheck_of_vals hTS_v39 hTR_v39 hPK_z39 hPK_v39 (by decide +kernel)

def sheet55 : Device := ⟨⟨74, 101, 29, 29, 12, 10, 123⟩, 25000, 9⟩

private def cML_z55 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_z55 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226]
private theorem hMF_z55 : cFastB 29 29 12 130 29 29 = 234 := by decide +kernel
private theorem hsB_z55 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem hML_z55 : buildCMid 29 29 12 130 (nmin (101 + 1) 29) 0 = cML_z55 := by decide +kernel
private theorem hRL_z55 : buildRInf 9 234 200 1 = rIL_z55 := by decide +kernel
private theorem hPK_z55_0 : pluckerChunk 101 29 29 12 130 9 15 cML_z55 rIL_z55 234 40 119 0 0 = (366311, 5470354) := by decide +kernel
private theorem hPK_z55_1 : pluckerChunk 101 29 29 12 130 9 15 cML_z55 rIL_z55 234 40 79 366311 5470354 = (780751, 22224414) := by decide +kernel
private theorem hPK_z55_2 : pluckerChunk 101 29 29 12 130 9 15 cML_z55 rIL_z55 234 40 39 780751 22224414 = (852240, 27415568) := by decide +kernel
private theorem hPK_z55_3 : pluckerChunk 101 29 29 12 130 9 15 cML_z55 rIL_z55 234 39 0 852240 27415568 = (852240, 27415568) := by decide +kernel
private theorem hPK_z55 : pluckerUGFast 101 29 29 12 130 9 = (852240, 27415568) := by
  apply pluckerUGFast_of_chunk hMF_z55 hsB_z55 hML_z55 hRL_z55
  rw [show 29 + 130 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_z55_0]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_z55_1]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_z55_2]
  exact hPK_z55_3
private def cML_v55 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_v55 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215]
private theorem hMF_v55 : cFastB 29 29 12 130 29 29 = 234 := by decide +kernel
private theorem hsB_v55 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem hML_v55 : buildCMid 29 29 12 130 (nmin (101 + 1) 29) 0 = cML_v55 := by decide +kernel
private theorem hRL_v55 : buildRInf 10 234 200 1 = rIL_v55 := by decide +kernel
private theorem hTS_v55 : triStatsFast 101 29 29 12 = (20475, 1177644, 378313) := by decide +kernel
private theorem hTR_v55_0 : triRankChunk 74 29 29 12 80 22 0 = 341544 := by decide +kernel
private theorem hTR_v55_1 : triRankChunk 74 29 29 12 22 0 341544 = 449292 := by decide +kernel
private theorem hTR_v55 : triRankFastB 74 101 29 29 12 = 449292 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_v55_0]
  exact hTR_v55_1
private theorem hPK_v55_0 : pluckerChunk 101 29 29 12 130 10 15 cML_v55 rIL_v55 234 40 119 0 0 = (361076, 5772922) := by decide +kernel
private theorem hPK_v55_1 : pluckerChunk 101 29 29 12 130 10 15 cML_v55 rIL_v55 234 40 79 361076 5772922 = (764396, 22533262) := by decide +kernel
private theorem hPK_v55_2 : pluckerChunk 101 29 29 12 130 10 15 cML_v55 rIL_v55 234 40 39 764396 22533262 = (829121, 27289844) := by decide +kernel
private theorem hPK_v55_3 : pluckerChunk 101 29 29 12 130 10 15 cML_v55 rIL_v55 234 39 0 829121 27289844 = (829121, 27289844) := by decide +kernel
private theorem hPK_v55 : pluckerUGFast 101 29 29 12 130 10 = (829121, 27289844) := by
  apply pluckerUGFast_of_chunk hMF_v55 hsB_v55 hML_v55 hRL_v55
  rw [show 29 + 130 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_v55_0]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_v55_1]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_v55_2]
  exact hPK_v55_3

theorem entry55_3001 : proved 3001 3322 sheet55 := by
  change skewCheck 3001 3322 25000 9 ⟨74, 101, 29, 29, 12, 10, 123⟩ = true
  exact skewCheck_of_vals hTS_v55 hTR_v55 hPK_z55 hPK_v55 (by decide +kernel)

def sheet71 : Device := ⟨⟨57, 78, 22, 22, 9, 4, 90⟩, 25000, 7⟩

private def cML_z71 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_z71 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem hMF_z71 : cFastB 22 22 9 100 22 22 = 140 := by decide +kernel
private theorem hsB_z71 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem hML_z71 : buildCMid 22 22 9 100 (nmin (78 + 1) 22) 0 = cML_z71 := by decide +kernel
private theorem hRL_z71 : buildRInf 7 140 200 1 = rIL_z71 := by decide +kernel
private theorem hPK_z71_0 : pluckerChunk 78 22 22 9 100 7 11 cML_z71 rIL_z71 140 40 82 0 0 = (190834, 2895289) := by decide +kernel
private theorem hPK_z71_1 : pluckerChunk 78 22 22 9 100 7 11 cML_z71 rIL_z71 140 40 42 190834 2895289 = (305764, 7652887) := by decide +kernel
private theorem hPK_z71_2 : pluckerChunk 78 22 22 9 100 7 11 cML_z71 rIL_z71 140 40 2 305764 7652887 = (306250, 7687611) := by decide +kernel
private theorem hPK_z71_3 : pluckerChunk 78 22 22 9 100 7 11 cML_z71 rIL_z71 140 2 0 306250 7687611 = (306250, 7687611) := by decide +kernel
private theorem hPK_z71 : pluckerUGFast 78 22 22 9 100 7 = (306250, 7687611) := by
  apply pluckerUGFast_of_chunk hMF_z71 hsB_z71 hML_z71 hRL_z71
  rw [show 22 + 100 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_z71_0]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_z71_1]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_z71_2]
  exact hPK_z71_3
private def cML_v71 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_v71 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139]
private theorem hMF_v71 : cFastB 22 22 9 100 22 22 = 140 := by decide +kernel
private theorem hsB_v71 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem hML_v71 : buildCMid 22 22 9 100 (nmin (78 + 1) 22) 0 = cML_v71 := by decide +kernel
private theorem hRL_v71 : buildRInf 4 140 200 1 = rIL_v71 := by decide +kernel
private theorem hTS_v71 : triStatsFast 78 22 22 9 = (9520, 421925, 132910) := by decide +kernel
private theorem hTR_v71_0 : triRankChunk 57 22 22 9 79 0 0 = 161400 := by decide +kernel
private theorem hTR_v71 : triRankFastB 57 78 22 22 9 = 161400 := by
  apply triRankFastB_of_chunk
  exact hTR_v71_0
private theorem hPK_v71_0 : pluckerChunk 78 22 22 9 100 4 11 cML_v71 rIL_v71 140 40 82 0 0 = (203674, 2386652) := by decide +kernel
private theorem hPK_v71_1 : pluckerChunk 78 22 22 9 100 4 11 cML_v71 rIL_v71 140 40 42 203674 2386652 = (341075, 7632480) := by decide +kernel
private theorem hPK_v71_2 : pluckerChunk 78 22 22 9 100 4 11 cML_v71 rIL_v71 140 40 2 341075 7632480 = (343706, 7809279) := by decide +kernel
private theorem hPK_v71_3 : pluckerChunk 78 22 22 9 100 4 11 cML_v71 rIL_v71 140 2 0 343706 7809279 = (343706, 7809279) := by decide +kernel
private theorem hPK_v71 : pluckerUGFast 78 22 22 9 100 4 = (343706, 7809279) := by
  apply pluckerUGFast_of_chunk hMF_v71 hsB_v71 hML_v71 hRL_v71
  rw [show 22 + 100 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_v71_0]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_v71_1]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_v71_2]
  exact hPK_v71_3

theorem entry71_3201 : proved 3201 3322 sheet71 := by
  change skewCheck 3201 3322 25000 7 ⟨57, 78, 22, 22, 9, 4, 90⟩ = true
  exact skewCheck_of_vals hTS_v71 hTR_v71 hPK_z71 hPK_v71 (by decide +kernel)

def sheet87 : Device := ⟨⟨49, 67, 21, 21, 9, 7, 96⟩, 99, 0⟩

private def cML_z87 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_z87 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem hMF_z87 : cFastB 21 21 9 88 21 21 = 130 := by decide +kernel
private theorem hsB_z87 : Nat.sqrt 130 = 11 := by decide +kernel
private theorem hML_z87 : buildCMid 21 21 9 88 (nmin (67 + 1) 21) 0 = cML_z87 := by decide +kernel
private theorem hRL_z87 : buildRInf 0 130 200 1 = rIL_z87 := by decide +kernel
private theorem hPK_z87_0 : pluckerChunk 67 21 21 9 88 0 11 cML_z87 rIL_z87 130 40 69 0 0 = (175843, 1133699) := by decide +kernel
private theorem hPK_z87_1 : pluckerChunk 67 21 21 9 88 0 11 cML_z87 rIL_z87 130 40 29 175843 1133699 = (286986, 4470022) := by decide +kernel
private theorem hPK_z87_2 : pluckerChunk 67 21 21 9 88 0 11 cML_z87 rIL_z87 130 29 0 286986 4470022 = (288154, 4538393) := by decide +kernel
private theorem hPK_z87 : pluckerUGFast 67 21 21 9 88 0 = (288154, 4538393) := by
  apply pluckerUGFast_of_chunk hMF_z87 hsB_z87 hML_z87 hRL_z87
  rw [show 21 + 88 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_z87_0]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_z87_1]
  exact hPK_z87_2
private def cML_v87 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_v87 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem hMF_v87 : cFastB 21 21 9 88 21 21 = 130 := by decide +kernel
private theorem hsB_v87 : Nat.sqrt 130 = 11 := by decide +kernel
private theorem hML_v87 : buildCMid 21 21 9 88 (nmin (67 + 1) 21) 0 = cML_v87 := by decide +kernel
private theorem hRL_v87 : buildRInf 7 130 200 1 = rIL_v87 := by decide +kernel
private theorem hTS_v87 : triStatsFast 67 21 21 9 = (7475, 288210, 99745) := by decide +kernel
private theorem hTR_v87_0 : triRankChunk 49 21 21 9 68 0 0 = 107396 := by decide +kernel
private theorem hTR_v87 : triRankFastB 49 67 21 21 9 = 107396 := by
  apply triRankFastB_of_chunk
  exact hTR_v87_0
private theorem hPK_v87_0 : pluckerChunk 67 21 21 9 88 7 11 cML_v87 rIL_v87 130 40 69 0 0 = (143515, 2201926) := by decide +kernel
private theorem hPK_v87_1 : pluckerChunk 67 21 21 9 88 7 11 cML_v87 rIL_v87 130 40 29 143515 2201926 = (199158, 4357358) := by decide +kernel
private theorem hPK_v87_2 : pluckerChunk 67 21 21 9 88 7 11 cML_v87 rIL_v87 130 29 0 199158 4357358 = (199158, 4357358) := by decide +kernel
private theorem hPK_v87 : pluckerUGFast 67 21 21 9 88 7 = (199158, 4357358) := by
  apply pluckerUGFast_of_chunk hMF_v87 hsB_v87 hML_v87 hRL_v87
  rw [show 21 + 88 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_v87_0]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_v87_1]
  exact hPK_v87_2

theorem entry87_3201 : proved 3201 3322 sheet87 := by
  change skewCheck 3201 3322 99 0 ⟨49, 67, 21, 21, 9, 7, 96⟩ = true
  exact skewCheck_of_vals hTS_v87 hTR_v87 hPK_z87 hPK_v87 (by decide +kernel)

def sheet103 : Device := ⟨⟨42, 58, 16, 16, 6, 1, 117⟩, 25000, 5⟩

private def cML_z103 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_z103 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem hMF_z103 : cFastB 16 16 6 74 16 16 = 77 := by decide +kernel
private theorem hsB_z103 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem hML_z103 : buildCMid 16 16 6 74 (nmin (58 + 1) 16) 0 = cML_z103 := by decide +kernel
private theorem hRL_z103 : buildRInf 5 77 200 1 = rIL_z103 := by decide +kernel
private theorem hPK_z103_0 : pluckerChunk 58 16 16 6 74 5 8 cML_z103 rIL_z103 77 40 50 0 0 = (79586, 1186442) := by decide +kernel
private theorem hPK_z103_1 : pluckerChunk 58 16 16 6 74 5 8 cML_z103 rIL_z103 77 40 10 79586 1186442 = (95262, 1785455) := by decide +kernel
private theorem hPK_z103_2 : pluckerChunk 58 16 16 6 74 5 8 cML_z103 rIL_z103 77 10 0 95262 1785455 = (95262, 1785455) := by decide +kernel
private theorem hPK_z103 : pluckerUGFast 58 16 16 6 74 5 = (95262, 1785455) := by
  apply pluckerUGFast_of_chunk hMF_z103 hsB_z103 hML_z103 hRL_z103
  rw [show 16 + 74 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_z103_0]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_z103_1]
  exact hPK_z103_2
private def cML_v103 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_v103 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_v103 : cFastB 16 16 6 74 16 16 = 77 := by decide +kernel
private theorem hsB_v103 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem hML_v103 : buildCMid 16 16 6 74 (nmin (58 + 1) 16) 0 = cML_v103 := by decide +kernel
private theorem hRL_v103 : buildRInf 1 77 200 1 = rIL_v103 := by decide +kernel
private theorem hTS_v103 : triStatsFast 58 16 16 6 = (3927, 129052, 39263) := by decide +kernel
private theorem hTR_v103_0 : triRankChunk 42 16 16 6 59 0 0 = 48930 := by decide +kernel
private theorem hTR_v103 : triRankFastB 42 58 16 16 6 = 48930 := by
  apply triRankFastB_of_chunk
  exact hTR_v103_0
private theorem hPK_v103_0 : pluckerChunk 58 16 16 6 74 1 8 cML_v103 rIL_v103 77 40 50 0 0 = (92240, 912204) := by decide +kernel
private theorem hPK_v103_1 : pluckerChunk 58 16 16 6 74 1 8 cML_v103 rIL_v103 77 40 10 92240 912204 = (119463, 1832009) := by decide +kernel
private theorem hPK_v103_2 : pluckerChunk 58 16 16 6 74 1 8 cML_v103 rIL_v103 77 10 0 119463 1832009 = (119463, 1832009) := by decide +kernel
private theorem hPK_v103 : pluckerUGFast 58 16 16 6 74 1 = (119463, 1832009) := by
  apply pluckerUGFast_of_chunk hMF_v103 hsB_v103 hML_v103 hRL_v103
  rw [show 16 + 74 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_v103_0]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_v103_1]
  exact hPK_v103_2

theorem entry103_3001 : proved 3001 3322 sheet103 := by
  change skewCheck 3001 3322 25000 5 ⟨42, 58, 16, 16, 6, 1, 117⟩ = true
  exact skewCheck_of_vals hTS_v103 hTR_v103 hPK_z103 hPK_v103 (by decide +kernel)

def sheet119 : Device := ⟨⟨31, 42, 12, 12, 4, 1, 250⟩, 229, 0⟩

private def cML_z119 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_z119 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem hMF_z119 : cFastB 12 12 4 54 12 12 = 45 := by decide +kernel
private theorem hsB_z119 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem hML_z119 : buildCMid 12 12 4 54 (nmin (42 + 1) 12) 0 = cML_z119 := by decide +kernel
private theorem hRL_z119 : buildRInf 0 45 200 1 = rIL_z119 := by decide +kernel
private theorem hPK_z119_0 : pluckerChunk 42 12 12 4 54 0 6 cML_z119 rIL_z119 45 40 26 0 0 = (37196, 338886) := by decide +kernel
private theorem hPK_z119_1 : pluckerChunk 42 12 12 4 54 0 6 cML_z119 rIL_z119 45 26 0 37196 338886 = (39660, 414787) := by decide +kernel
private theorem hPK_z119 : pluckerUGFast 42 12 12 4 54 0 = (39660, 414787) := by
  apply pluckerUGFast_of_chunk hMF_z119 hsB_z119 hML_z119 hRL_z119
  rw [show 12 + 54 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_z119_0]
  exact hPK_z119_1
private def cML_v119 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_v119 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39]
private theorem hMF_v119 : cFastB 12 12 4 54 12 12 = 45 := by decide +kernel
private theorem hsB_v119 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem hML_v119 : buildCMid 12 12 4 54 (nmin (42 + 1) 12) 0 = cML_v119 := by decide +kernel
private theorem hRL_v119 : buildRInf 1 45 200 1 = rIL_v119 := by decide +kernel
private theorem hTS_v119 : triStatsFast 42 12 12 4 = (1665, 39765, 12190) := by decide +kernel
private theorem hTR_v119_0 : triRankChunk 31 12 12 4 43 0 0 = 15730 := by decide +kernel
private theorem hTR_v119 : triRankFastB 31 42 12 12 4 = 15730 := by
  apply triRankFastB_of_chunk
  exact hTR_v119_0
private theorem hPK_v119_0 : pluckerChunk 42 12 12 4 54 1 6 cML_v119 rIL_v119 45 40 26 0 0 = (34403, 362713) := by decide +kernel
private theorem hPK_v119_1 : pluckerChunk 42 12 12 4 54 1 6 cML_v119 rIL_v119 45 26 0 34403 362713 = (35918, 411976) := by decide +kernel
private theorem hPK_v119 : pluckerUGFast 42 12 12 4 54 1 = (35918, 411976) := by
  apply pluckerUGFast_of_chunk hMF_v119 hsB_v119 hML_v119 hRL_v119
  rw [show 12 + 54 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_v119_0]
  exact hPK_v119_1

theorem entry119_2901 : proved 2901 3322 sheet119 := by
  change skewCheck 2901 3322 229 0 ⟨31, 42, 12, 12, 4, 1, 250⟩ = true
  exact skewCheck_of_vals hTS_v119 hTR_v119 hPK_z119 hPK_v119 (by decide +kernel)


end Koala7039.Projection.Cases
