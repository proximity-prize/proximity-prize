import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
namespace Koala7039.Projection
open Koala7000.MiddleBanks
def device31 : Device := ⟨⟨183, 251, 74, 74, 29, 74, 748⟩, 8500000, 29⟩

private def cML_z31 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 795, 825, 855, 885, 915, 945, 974, 1002, 1029, 1055, 1080, 1104, 1127, 1149, 1170, 1190, 1209, 1227, 1244, 1260, 1275, 1289, 1302, 1314, 1325, 1335, 1344, 1352, 1359, 1365, 1370, 1374, 1377, 1379]
private def rIL_z31 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 720, 765, 811, 857, 904, 951, 999, 1047, 1096, 1145, 1195, 1245, 1296, 1347]
private theorem hMF_z31 : cFastB 74 74 29 325 74 74 = 1380 := by decide +kernel
private theorem hsB_z31 : Nat.sqrt 1380 = 37 := by decide +kernel
private theorem hML_z31 : buildCMid 74 74 29 325 (nmin (251 + 1) 74) 0 = cML_z31 := by decide +kernel
private theorem hRL_z31 : buildRInf 29 1380 200 1 = rIL_z31 := by decide +kernel
private theorem hPK_z31_0 : pluckerChunk 251 74 74 29 325 29 37 cML_z31 rIL_z31 1380 40 359 0 0 = (1216551, 40152621) := by decide +kernel
private theorem hPK_z31_1 : pluckerChunk 251 74 74 29 325 29 37 cML_z31 rIL_z31 1380 40 319 1216551 40152621 = (8150581, 301821958) := by decide +kernel
private theorem hPK_z31_2 : pluckerChunk 251 74 74 29 325 29 37 cML_z31 rIL_z31 1380 40 279 8150581 301821958 = (16482227, 832120793) := by decide +kernel
private theorem hPK_z31_3 : pluckerChunk 251 74 74 29 325 29 37 cML_z31 rIL_z31 1380 40 239 16482227 832120793 = (22606107, 1465898193) := by decide +kernel
private theorem hPK_z31_4 : pluckerChunk 251 74 74 29 325 29 37 cML_z31 rIL_z31 1380 40 199 22606107 1465898193 = (26521987, 2026545993) := by decide +kernel
private theorem hPK_z31_5 : pluckerChunk 251 74 74 29 325 29 37 cML_z31 rIL_z31 1380 40 159 26521987 2026545993 = (28236428, 2338635778) := by decide +kernel
private theorem hPK_z31_6 : pluckerChunk 251 74 74 29 325 29 37 cML_z31 rIL_z31 1380 40 119 28236428 2338635778 = (28388385, 2371696349) := by decide +kernel
private theorem hPK_z31_7 : pluckerChunk 251 74 74 29 325 29 37 cML_z31 rIL_z31 1380 40 79 28388385 2371696349 = (28388385, 2371696349) := by decide +kernel
private theorem hPK_z31_8 : pluckerChunk 251 74 74 29 325 29 37 cML_z31 rIL_z31 1380 40 39 28388385 2371696349 = (28388385, 2371696349) := by decide +kernel
private theorem hPK_z31_9 : pluckerChunk 251 74 74 29 325 29 37 cML_z31 rIL_z31 1380 39 0 28388385 2371696349 = (28388385, 2371696349) := by decide +kernel
private theorem hPK_z31 : pluckerUGFast 251 74 74 29 325 29 = (28388385, 2371696349) := by
  apply pluckerUGFast_of_chunk hMF_z31 hsB_z31 hML_z31 hRL_z31
  rw [show 74 + 325 = 40 + 359 by decide, pluckerChunk_add, Nat.zero_add, hPK_z31_0]
  rw [show 359 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_z31_1]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_z31_2]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_z31_3]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_z31_4]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_z31_5]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_z31_6]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_z31_7]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_z31_8]
  exact hPK_z31_9
private def cML_v31 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 795, 825, 855, 885, 915, 945, 974, 1002, 1029, 1055, 1080, 1104, 1127, 1149, 1170, 1190, 1209, 1227, 1244, 1260, 1275, 1289, 1302, 1314, 1325, 1335, 1344, 1352, 1359, 1365, 1370, 1374, 1377, 1379]
private def rIL_v31 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200, 1261, 1323]
private theorem hMF_v31 : cFastB 74 74 29 325 74 74 = 1380 := by decide +kernel
private theorem hsB_v31 : Nat.sqrt 1380 = 37 := by decide +kernel
private theorem hML_v31 : buildCMid 74 74 29 325 (nmin (251 + 1) 74) 0 = cML_v31 := by decide +kernel
private theorem hRL_v31 : buildRInf 74 1380 200 1 = rIL_v31 := by decide +kernel
private theorem hTS_v31 : triStatsFast 251 74 74 29 = (296700, 42551495, 13967015) := by decide +kernel
private theorem hTR_v31_0 : triRankChunk 183 74 74 29 80 172 0 = 698285 := by decide +kernel
private theorem hTR_v31_1 : triRankChunk 183 74 74 29 80 92 698285 = 6609206 := by decide +kernel
private theorem hTR_v31_2 : triRankChunk 183 74 74 29 80 12 6609206 = 15751002 := by decide +kernel
private theorem hTR_v31_3 : triRankChunk 183 74 74 29 12 0 15751002 = 15814611 := by decide +kernel
private theorem hTR_v31 : triRankFastB 183 251 74 74 29 = 15814611 := by
  apply triRankFastB_of_chunk
  rw [show 251 + 1 = 80 + 172 by decide, triRankChunk_add, Nat.zero_add, hTR_v31_0]
  rw [show 172 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_v31_1]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_v31_2]
  exact hTR_v31_3
private theorem hPK_v31_0 : pluckerChunk 251 74 74 29 325 74 37 cML_v31 rIL_v31 1380 40 359 0 0 = (948801, 74020161) := by decide +kernel
private theorem hPK_v31_1 : pluckerChunk 251 74 74 29 325 74 37 cML_v31 rIL_v31 1380 40 319 948801 74020161 = (6177213, 507088710) := by decide +kernel
private theorem hPK_v31_2 : pluckerChunk 251 74 74 29 325 74 37 cML_v31 rIL_v31 1380 40 279 6177213 507088710 = (12005862, 1141542826) := by decide +kernel
private theorem hPK_v31_3 : pluckerChunk 251 74 74 29 325 74 37 cML_v31 rIL_v31 1380 40 239 12005862 1141542826 = (15626502, 1679248586) := by decide +kernel
private theorem hPK_v31_4 : pluckerChunk 251 74 74 29 325 74 37 cML_v31 rIL_v31 1380 40 199 15626502 1679248586 = (17056632, 1946906003) := by decide +kernel
private theorem hPK_v31_5 : pluckerChunk 251 74 74 29 325 74 37 cML_v31 rIL_v31 1380 40 159 17056632 1946906003 = (17131137, 1963527257) := by decide +kernel
private theorem hPK_v31_6 : pluckerChunk 251 74 74 29 325 74 37 cML_v31 rIL_v31 1380 40 119 17131137 1963527257 = (17131137, 1963527257) := by decide +kernel
private theorem hPK_v31_7 : pluckerChunk 251 74 74 29 325 74 37 cML_v31 rIL_v31 1380 40 79 17131137 1963527257 = (17131137, 1963527257) := by decide +kernel
private theorem hPK_v31_8 : pluckerChunk 251 74 74 29 325 74 37 cML_v31 rIL_v31 1380 40 39 17131137 1963527257 = (17131137, 1963527257) := by decide +kernel
private theorem hPK_v31_9 : pluckerChunk 251 74 74 29 325 74 37 cML_v31 rIL_v31 1380 39 0 17131137 1963527257 = (17131137, 1963527257) := by decide +kernel
private theorem hPK_v31 : pluckerUGFast 251 74 74 29 325 74 = (17131137, 1963527257) := by
  apply pluckerUGFast_of_chunk hMF_v31 hsB_v31 hML_v31 hRL_v31
  rw [show 74 + 325 = 40 + 359 by decide, pluckerChunk_add, Nat.zero_add, hPK_v31_0]
  rw [show 359 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_v31_1]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_v31_2]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_v31_3]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_v31_4]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_v31_5]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_v31_6]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_v31_7]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_v31_8]
  exact hPK_v31_9

theorem checked31_2031 : proved 2031 2600 device31 := by
  change skewCheck 2031 2600 8500000 29 ⟨183, 251, 74, 74, 29, 74, 748⟩ = true
  exact skewCheck_of_vals hTS_v31 hTR_v31 hPK_z31 hPK_v31 (by decide +kernel)

def device34 : Device := ⟨⟨96, 131, 40, 40, 15, 10, 141⟩, 8500000, 15⟩

private def cML_z34 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 311, 325, 338, 350, 361, 371, 380, 388, 395, 401, 406, 410, 413, 415]
private def rIL_z34 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396]
private theorem hMF_z34 : cFastB 40 40 15 171 40 40 = 416 := by decide +kernel
private theorem hsB_z34 : Nat.sqrt 416 = 20 := by decide +kernel
private theorem hML_z34 : buildCMid 40 40 15 171 (nmin (131 + 1) 40) 0 = cML_z34 := by decide +kernel
private theorem hRL_z34 : buildRInf 15 416 200 1 = rIL_z34 := by decide +kernel
private theorem hPK_z34_0 : pluckerChunk 131 40 40 15 171 15 20 cML_z34 rIL_z34 416 40 171 0 0 = (578651, 11075351) := by decide +kernel
private theorem hPK_z34_1 : pluckerChunk 131 40 40 15 171 15 20 cML_z34 rIL_z34 416 40 131 578651 11075351 = (1775617, 57185878) := by decide +kernel
private theorem hPK_z34_2 : pluckerChunk 131 40 40 15 171 15 20 cML_z34 rIL_z34 416 40 91 1775617 57185878 = (2307233, 97885016) := by decide +kernel
private theorem hPK_z34_3 : pluckerChunk 131 40 40 15 171 15 20 cML_z34 rIL_z34 416 40 51 2307233 97885016 = (2343943, 101854825) := by decide +kernel
private theorem hPK_z34_4 : pluckerChunk 131 40 40 15 171 15 20 cML_z34 rIL_z34 416 40 11 2343943 101854825 = (2343943, 101854825) := by decide +kernel
private theorem hPK_z34_5 : pluckerChunk 131 40 40 15 171 15 20 cML_z34 rIL_z34 416 11 0 2343943 101854825 = (2343943, 101854825) := by decide +kernel
private theorem hPK_z34 : pluckerUGFast 131 40 40 15 171 15 = (2343943, 101854825) := by
  apply pluckerUGFast_of_chunk hMF_z34 hsB_z34 hML_z34 hRL_z34
  rw [show 40 + 171 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_z34_0]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_z34_1]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_z34_2]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z34_3]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z34_4]
  exact hPK_z34_5
private def cML_v34 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 311, 325, 338, 350, 361, 371, 380, 388, 395, 401, 406, 410, 413, 415]
private def rIL_v34 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411]
private theorem hMF_v34 : cFastB 40 40 15 171 40 40 = 416 := by decide +kernel
private theorem hsB_v34 : Nat.sqrt 416 = 20 := by decide +kernel
private theorem hML_v34 : buildCMid 40 40 15 171 (nmin (131 + 1) 40) 0 = cML_v34 := by decide +kernel
private theorem hRL_v34 : buildRInf 10 416 200 1 = rIL_v34 := by decide +kernel
private theorem hTS_v34 : triStatsFast 131 40 40 15 = (46592, 3501576, 1172880) := by decide +kernel
private theorem hTR_v34_0 : triRankChunk 96 40 40 15 80 52 0 = 488539 := by decide +kernel
private theorem hTR_v34_1 : triRankChunk 96 40 40 15 52 0 488539 = 1310035 := by decide +kernel
private theorem hTR_v34 : triRankFastB 96 131 40 40 15 = 1310035 := by
  apply triRankFastB_of_chunk
  rw [show 131 + 1 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_v34_0]
  exact hTR_v34_1
private theorem hPK_v34_0 : pluckerChunk 131 40 40 15 171 10 20 cML_v34 rIL_v34 416 40 171 0 0 = (608051, 8595841) := by decide +kernel
private theorem hPK_v34_1 : pluckerChunk 131 40 40 15 171 10 20 cML_v34 rIL_v34 416 40 131 608051 8595841 = (1902782, 51017022) := by decide +kernel
private theorem hPK_v34_2 : pluckerChunk 131 40 40 15 171 10 20 cML_v34 rIL_v34 416 40 91 1902782 51017022 = (2534422, 95840181) := by decide +kernel
private theorem hPK_v34_3 : pluckerChunk 131 40 40 15 171 10 20 cML_v34 rIL_v34 416 40 51 2534422 95840181 = (2610693, 103694724) := by decide +kernel
private theorem hPK_v34_4 : pluckerChunk 131 40 40 15 171 10 20 cML_v34 rIL_v34 416 40 11 2610693 103694724 = (2610693, 103694724) := by decide +kernel
private theorem hPK_v34_5 : pluckerChunk 131 40 40 15 171 10 20 cML_v34 rIL_v34 416 11 0 2610693 103694724 = (2610693, 103694724) := by decide +kernel
private theorem hPK_v34 : pluckerUGFast 131 40 40 15 171 10 = (2610693, 103694724) := by
  apply pluckerUGFast_of_chunk hMF_v34 hsB_v34 hML_v34 hRL_v34
  rw [show 40 + 171 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_v34_0]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_v34_1]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_v34_2]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v34_3]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v34_4]
  exact hPK_v34_5

theorem checked34_2031 : proved 2031 2600 device34 := by
  change skewCheck 2031 2600 8500000 15 ⟨96, 131, 40, 40, 15, 10, 141⟩ = true
  exact skewCheck_of_vals hTS_v34 hTR_v34 hPK_z34 hPK_v34 (by decide +kernel)

def device37 : Device := ⟨⟨55, 75, 23, 23, 10, 1, 79⟩, 79, 0⟩

private def cML_z37 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_z37 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144]
private theorem hMF_z37 : cFastB 23 23 10 98 23 23 = 154 := by decide +kernel
private theorem hsB_z37 : Nat.sqrt 154 = 12 := by decide +kernel
private theorem hML_z37 : buildCMid 23 23 10 98 (nmin (75 + 1) 23) 0 = cML_z37 := by decide +kernel
private theorem hRL_z37 : buildRInf 0 154 200 1 = rIL_z37 := by decide +kernel
private theorem hPK_z37_0 : pluckerChunk 75 23 23 10 98 0 12 cML_z37 rIL_z37 154 40 81 0 0 = (228082, 1346012) := by decide +kernel
private theorem hPK_z37_1 : pluckerChunk 75 23 23 10 98 0 12 cML_z37 rIL_z37 154 40 41 228082 1346012 = (416340, 6892654) := by decide +kernel
private theorem hPK_z37_2 : pluckerChunk 75 23 23 10 98 0 12 cML_z37 rIL_z37 154 40 1 416340 6892654 = (427518, 7546789) := by decide +kernel
private theorem hPK_z37_3 : pluckerChunk 75 23 23 10 98 0 12 cML_z37 rIL_z37 154 1 0 427518 7546789 = (427518, 7546789) := by decide +kernel
private theorem hPK_z37 : pluckerUGFast 75 23 23 10 98 0 = (427518, 7546789) := by
  apply pluckerUGFast_of_chunk hMF_z37 hsB_z37 hML_z37 hRL_z37
  rw [show 23 + 98 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_z37_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_z37_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_z37_2]
  exact hPK_z37_3
private def cML_v37 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_v37 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153]
private theorem hMF_v37 : cFastB 23 23 10 98 23 23 = 154 := by decide +kernel
private theorem hsB_v37 : Nat.sqrt 154 = 12 := by decide +kernel
private theorem hML_v37 : buildCMid 23 23 10 98 (nmin (75 + 1) 23) 0 = cML_v37 := by decide +kernel
private theorem hRL_v37 : buildRInf 1 154 200 1 = rIL_v37 := by decide +kernel
private theorem hTS_v37 : triStatsFast 75 23 23 10 = (9933, 427581, 145662) := by decide +kernel
private theorem hTR_v37_0 : triRankChunk 55 23 23 10 76 0 0 = 161025 := by decide +kernel
private theorem hTR_v37 : triRankFastB 55 75 23 23 10 = 161025 := by
  apply triRankFastB_of_chunk
  exact hTR_v37_0
private theorem hPK_v37_0 : pluckerChunk 75 23 23 10 98 1 12 cML_v37 rIL_v37 154 40 81 0 0 = (222296, 1627726) := by decide +kernel
private theorem hPK_v37_1 : pluckerChunk 75 23 23 10 98 1 12 cML_v37 rIL_v37 154 40 41 222296 1627726 = (394834, 7090566) := by decide +kernel
private theorem hPK_v37_2 : pluckerChunk 75 23 23 10 98 1 12 cML_v37 rIL_v37 154 40 1 394834 7090566 = (402094, 7529752) := by decide +kernel
private theorem hPK_v37_3 : pluckerChunk 75 23 23 10 98 1 12 cML_v37 rIL_v37 154 1 0 402094 7529752 = (402094, 7529752) := by decide +kernel
private theorem hPK_v37 : pluckerUGFast 75 23 23 10 98 1 = (402094, 7529752) := by
  apply pluckerUGFast_of_chunk hMF_v37 hsB_v37 hML_v37 hRL_v37
  rw [show 23 + 98 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_v37_0]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_v37_1]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_v37_2]
  exact hPK_v37_3

theorem checked37_2031 : proved 2031 2600 device37 := by
  change skewCheck 2031 2600 79 0 ⟨55, 75, 23, 23, 10, 1, 79⟩ = true
  exact skewCheck_of_vals hTS_v37 hTR_v37 hPK_z37 hPK_v37 (by decide +kernel)


end Koala7039.Projection
