import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part30
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats251_74_74_29 : triStatsFast 251 74 74 29 = (296700, 42551495, 13967015) := by decide +kernel

private theorem projectionRank183_251_74_74_29_0 : triRankChunk 183 74 74 29 70 182 0 = 447369 := by decide +kernel
private theorem projectionRank183_251_74_74_29_1 : triRankChunk 183 74 74 29 70 112 447369 = 4359802 := by decide +kernel
private theorem projectionRank183_251_74_74_29_2 : triRankChunk 183 74 74 29 70 42 4359802 = 13850901 := by decide +kernel
private theorem projectionRank183_251_74_74_29_3 : triRankChunk 183 74 74 29 42 0 13850901 = 15814611 := by decide +kernel
theorem projectionRank183_251_74_74_29 : triRankFastB 183 251 74 74 29 = 15814611 := by
  apply triRankFastB_of_chunk
  rw [show 251 + 1 = 70 + 182 by decide, triRankChunk_add, Nat.zero_add, projectionRank183_251_74_74_29_0]
  rw [show 182 = 70 + 112 by decide, triRankChunk_add, Nat.zero_add, projectionRank183_251_74_74_29_1]
  rw [show 112 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, projectionRank183_251_74_74_29_2]
  exact projectionRank183_251_74_74_29_3
private def cML_projectionUG251_74_74_29_29 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 795, 825, 855, 885, 915, 945, 974, 1002, 1029, 1055, 1080, 1104, 1127, 1149, 1170, 1190, 1209, 1227, 1244, 1260, 1275, 1289, 1302, 1314, 1325, 1335, 1344, 1352, 1359, 1365, 1370, 1374, 1377, 1379]
private def rIL_projectionUG251_74_74_29_29 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 720, 765, 811, 857, 904, 951, 999, 1047, 1096, 1145, 1195, 1245, 1296, 1347]
private theorem cMF_projectionUG251_74_74_29_29 : cFastB 74 74 29 325 74 74 = 1380 := by decide +kernel
private theorem root_projectionUG251_74_74_29_29 : Nat.sqrt 1380 = 37 := by decide +kernel
private theorem cm_projectionUG251_74_74_29_29 : buildCMid 74 74 29 325 (nmin (251 + 1) 74) 0 = cML_projectionUG251_74_74_29_29 := by decide +kernel
private theorem rl_projectionUG251_74_74_29_29 : buildRInf 29 1380 200 1 = rIL_projectionUG251_74_74_29_29 := by decide +kernel
private theorem projectionUG251_74_74_29_29_0 : pluckerChunk 251 74 74 29 325 29 37 cML_projectionUG251_74_74_29_29 rIL_projectionUG251_74_74_29_29 1380 26 373 0 0 = (364595, 11603990) := by decide +kernel
private theorem projectionUG251_74_74_29_29_1 : pluckerChunk 251 74 74 29 325 29 37 cML_projectionUG251_74_74_29_29 rIL_projectionUG251_74_74_29_29 1380 26 347 364595 11603990 = (2537415, 86336628) := by decide +kernel
private theorem projectionUG251_74_74_29_29_2 : pluckerChunk 251 74 74 29 325 29 37 cML_projectionUG251_74_74_29_29 rIL_projectionUG251_74_74_29_29 1380 26 321 2537415 86336628 = (7676258, 281161672) := by decide +kernel
private theorem projectionUG251_74_74_29_29_3 : pluckerChunk 251 74 74 29 325 29 37 cML_projectionUG251_74_74_29_29 rIL_projectionUG251_74_74_29_29 1380 26 295 7676258 281161672 = (13414435, 597700905) := by decide +kernel
private theorem projectionUG251_74_74_29_29_4 : pluckerChunk 251 74 74 29 325 29 37 cML_projectionUG251_74_74_29_29 rIL_projectionUG251_74_74_29_29 1380 26 269 13414435 597700905 = (18220197, 987761043) := by decide +kernel
private theorem projectionUG251_74_74_29_29_5 : pluckerChunk 251 74 74 29 325 29 37 cML_projectionUG251_74_74_29_29 rIL_projectionUG251_74_74_29_29 1380 26 243 18220197 987761043 = (22093079, 1402896725) := by decide +kernel
private theorem projectionUG251_74_74_29_29_6 : pluckerChunk 251 74 74 29 325 29 37 cML_projectionUG251_74_74_29_29 rIL_projectionUG251_74_74_29_29 1380 26 217 22093079 1402896725 = (25033081, 1794598191) := by decide +kernel
private theorem projectionUG251_74_74_29_29_7 : pluckerChunk 251 74 74 29 325 29 37 cML_projectionUG251_74_74_29_29 rIL_projectionUG251_74_74_29_29 1380 26 191 25033081 1794598191 = (27040203, 2114355681) := by decide +kernel
private theorem projectionUG251_74_74_29_29_8 : pluckerChunk 251 74 74 29 325 29 37 cML_projectionUG251_74_74_29_29 rIL_projectionUG251_74_74_29_29 1380 26 165 27040203 2114355681 = (28115741, 2313880776) := by decide +kernel
private theorem projectionUG251_74_74_29_29_9 : pluckerChunk 251 74 74 29 325 29 37 cML_projectionUG251_74_74_29_29 rIL_projectionUG251_74_74_29_29 1380 26 139 28115741 2313880776 = (28385918, 2371104905) := by decide +kernel
private theorem projectionUG251_74_74_29_29_10 : pluckerChunk 251 74 74 29 325 29 37 cML_projectionUG251_74_74_29_29 rIL_projectionUG251_74_74_29_29 1380 26 113 28385918 2371104905 = (28388385, 2371696349) := by decide +kernel
private theorem projectionUG251_74_74_29_29_11 : pluckerChunk 251 74 74 29 325 29 37 cML_projectionUG251_74_74_29_29 rIL_projectionUG251_74_74_29_29 1380 26 87 28388385 2371696349 = (28388385, 2371696349) := by decide +kernel
private theorem projectionUG251_74_74_29_29_12 : pluckerChunk 251 74 74 29 325 29 37 cML_projectionUG251_74_74_29_29 rIL_projectionUG251_74_74_29_29 1380 26 61 28388385 2371696349 = (28388385, 2371696349) := by decide +kernel
private theorem projectionUG251_74_74_29_29_13 : pluckerChunk 251 74 74 29 325 29 37 cML_projectionUG251_74_74_29_29 rIL_projectionUG251_74_74_29_29 1380 26 35 28388385 2371696349 = (28388385, 2371696349) := by decide +kernel
private theorem projectionUG251_74_74_29_29_14 : pluckerChunk 251 74 74 29 325 29 37 cML_projectionUG251_74_74_29_29 rIL_projectionUG251_74_74_29_29 1380 26 9 28388385 2371696349 = (28388385, 2371696349) := by decide +kernel
private theorem projectionUG251_74_74_29_29_15 : pluckerChunk 251 74 74 29 325 29 37 cML_projectionUG251_74_74_29_29 rIL_projectionUG251_74_74_29_29 1380 9 0 28388385 2371696349 = (28388385, 2371696349) := by decide +kernel
theorem projectionUG251_74_74_29_29 : pluckerUGFast 251 74 74 29 325 29 = (28388385, 2371696349) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG251_74_74_29_29 root_projectionUG251_74_74_29_29 cm_projectionUG251_74_74_29_29 rl_projectionUG251_74_74_29_29
  rw [show 74 + 325 = 26 + 373 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_29_0]
  rw [show 373 = 26 + 347 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_29_1]
  rw [show 347 = 26 + 321 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_29_2]
  rw [show 321 = 26 + 295 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_29_3]
  rw [show 295 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_29_4]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_29_5]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_29_6]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_29_7]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_29_8]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_29_9]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_29_10]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_29_11]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_29_12]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_29_13]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_29_14]
  exact projectionUG251_74_74_29_29_15
private def cML_projectionUG251_74_74_29_74 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 795, 825, 855, 885, 915, 945, 974, 1002, 1029, 1055, 1080, 1104, 1127, 1149, 1170, 1190, 1209, 1227, 1244, 1260, 1275, 1289, 1302, 1314, 1325, 1335, 1344, 1352, 1359, 1365, 1370, 1374, 1377, 1379]
private def rIL_projectionUG251_74_74_29_74 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200, 1261, 1323]
private theorem cMF_projectionUG251_74_74_29_74 : cFastB 74 74 29 325 74 74 = 1380 := by decide +kernel
private theorem root_projectionUG251_74_74_29_74 : Nat.sqrt 1380 = 37 := by decide +kernel
private theorem cm_projectionUG251_74_74_29_74 : buildCMid 74 74 29 325 (nmin (251 + 1) 74) 0 = cML_projectionUG251_74_74_29_74 := by decide +kernel
private theorem rl_projectionUG251_74_74_29_74 : buildRInf 74 1380 200 1 = rIL_projectionUG251_74_74_29_74 := by decide +kernel
private theorem projectionUG251_74_74_29_74_0 : pluckerChunk 251 74 74 29 325 74 37 cML_projectionUG251_74_74_29_74 rIL_projectionUG251_74_74_29_74 1380 26 373 0 0 = (286790, 22034270) := by decide +kernel
private theorem projectionUG251_74_74_29_74_1 : pluckerChunk 251 74 74 29 325 74 37 cML_projectionUG251_74_74_29_74 rIL_projectionUG251_74_74_29_74 1380 26 347 286790 22034270 = (1963530, 155200803) := by decide +kernel
private theorem projectionUG251_74_74_29_74_2 : pluckerChunk 251 74 74 29 325 74 37 cML_projectionUG251_74_74_29_74 rIL_projectionUG251_74_74_29_74 1380 26 321 1963530 155200803 = (5827766, 475997709) := by decide +kernel
private theorem projectionUG251_74_74_29_74_3 : pluckerChunk 251 74 74 29 325 74 37 cML_projectionUG251_74_74_29_74 rIL_projectionUG251_74_74_29_74 1380 26 295 5827766 475997709 = (9939366, 889479018) := by decide +kernel
private theorem projectionUG251_74_74_29_74_4 : pluckerChunk 251 74 74 29 325 74 37 cML_projectionUG251_74_74_29_74 rIL_projectionUG251_74_74_29_74 1380 26 269 9939366 889479018 = (13118022, 1291939466) := by decide +kernel
private theorem projectionUG251_74_74_29_74_5 : pluckerChunk 251 74 74 29 325 74 37 cML_projectionUG251_74_74_29_74 rIL_projectionUG251_74_74_29_74 1380 26 243 13118022 1291939466 = (15363798, 1634865946) := by decide +kernel
private theorem projectionUG251_74_74_29_74_6 : pluckerChunk 251 74 74 29 325 74 37 cML_projectionUG251_74_74_29_74 rIL_projectionUG251_74_74_29_74 1380 26 217 15363798 1634865946 = (16676733, 1869750958) := by decide +kernel
private theorem projectionUG251_74_74_29_74_7 : pluckerChunk 251 74 74 29 325 74 37 cML_projectionUG251_74_74_29_74 rIL_projectionUG251_74_74_29_74 1380 26 191 16676733 1869750958 = (17114430, 1959651018) := by decide +kernel
private theorem projectionUG251_74_74_29_74_8 : pluckerChunk 251 74 74 29 325 74 37 cML_projectionUG251_74_74_29_74 rIL_projectionUG251_74_74_29_74 1380 26 165 17114430 1959651018 = (17131137, 1963527257) := by decide +kernel
private theorem projectionUG251_74_74_29_74_9 : pluckerChunk 251 74 74 29 325 74 37 cML_projectionUG251_74_74_29_74 rIL_projectionUG251_74_74_29_74 1380 26 139 17131137 1963527257 = (17131137, 1963527257) := by decide +kernel
private theorem projectionUG251_74_74_29_74_10 : pluckerChunk 251 74 74 29 325 74 37 cML_projectionUG251_74_74_29_74 rIL_projectionUG251_74_74_29_74 1380 26 113 17131137 1963527257 = (17131137, 1963527257) := by decide +kernel
private theorem projectionUG251_74_74_29_74_11 : pluckerChunk 251 74 74 29 325 74 37 cML_projectionUG251_74_74_29_74 rIL_projectionUG251_74_74_29_74 1380 26 87 17131137 1963527257 = (17131137, 1963527257) := by decide +kernel
private theorem projectionUG251_74_74_29_74_12 : pluckerChunk 251 74 74 29 325 74 37 cML_projectionUG251_74_74_29_74 rIL_projectionUG251_74_74_29_74 1380 26 61 17131137 1963527257 = (17131137, 1963527257) := by decide +kernel
private theorem projectionUG251_74_74_29_74_13 : pluckerChunk 251 74 74 29 325 74 37 cML_projectionUG251_74_74_29_74 rIL_projectionUG251_74_74_29_74 1380 26 35 17131137 1963527257 = (17131137, 1963527257) := by decide +kernel
private theorem projectionUG251_74_74_29_74_14 : pluckerChunk 251 74 74 29 325 74 37 cML_projectionUG251_74_74_29_74 rIL_projectionUG251_74_74_29_74 1380 26 9 17131137 1963527257 = (17131137, 1963527257) := by decide +kernel
private theorem projectionUG251_74_74_29_74_15 : pluckerChunk 251 74 74 29 325 74 37 cML_projectionUG251_74_74_29_74 rIL_projectionUG251_74_74_29_74 1380 9 0 17131137 1963527257 = (17131137, 1963527257) := by decide +kernel
theorem projectionUG251_74_74_29_74 : pluckerUGFast 251 74 74 29 325 74 = (17131137, 1963527257) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG251_74_74_29_74 root_projectionUG251_74_74_29_74 cm_projectionUG251_74_74_29_74 rl_projectionUG251_74_74_29_74
  rw [show 74 + 325 = 26 + 373 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_74_0]
  rw [show 373 = 26 + 347 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_74_1]
  rw [show 347 = 26 + 321 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_74_2]
  rw [show 321 = 26 + 295 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_74_3]
  rw [show 295 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_74_4]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_74_5]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_74_6]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_74_7]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_74_8]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_74_9]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_74_10]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_74_11]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_74_12]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_74_13]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, projectionUG251_74_74_29_74_14]
  exact projectionUG251_74_74_29_74_15
theorem projectionStats257_77_77_28 : triStatsFast 257 77 77 28 = (318275, 46823400, 15414805) := by decide +kernel

private theorem projectionRank188_257_77_77_28_0 : triRankChunk 188 77 77 28 70 188 0 = 486508 := by decide +kernel
private theorem projectionRank188_257_77_77_28_1 : triRankChunk 188 77 77 28 70 118 486508 = 4554134 := by decide +kernel
private theorem projectionRank188_257_77_77_28_2 : triRankChunk 188 77 77 28 70 48 4554134 = 14664615 := by decide +kernel
private theorem projectionRank188_257_77_77_28_3 : triRankChunk 188 77 77 28 48 0 14664615 = 17465000 := by decide +kernel
theorem projectionRank188_257_77_77_28 : triRankFastB 188 257 77 77 28 = 17465000 := by
  apply triRankFastB_of_chunk
  rw [show 257 + 1 = 70 + 188 by decide, triRankChunk_add, Nat.zero_add, projectionRank188_257_77_77_28_0]
  rw [show 188 = 70 + 118 by decide, triRankChunk_add, Nat.zero_add, projectionRank188_257_77_77_28_1]
  rw [show 118 = 70 + 48 by decide, triRankChunk_add, Nat.zero_add, projectionRank188_257_77_77_28_2]
  exact projectionRank188_257_77_77_28_3
private def cML_projectionUG257_77_77_28_28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 696, 725, 754, 783, 812, 841, 870, 899, 928, 957, 986, 1015, 1044, 1072, 1099, 1125, 1150, 1174, 1197, 1219, 1240, 1260, 1279, 1297, 1314, 1330, 1345, 1359, 1372, 1384, 1395, 1405, 1414, 1422, 1429, 1435, 1440, 1444, 1447, 1449]
private def rIL_projectionUG257_77_77_28_28 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 674, 718, 762, 807, 852, 898, 944, 991, 1038, 1086, 1134, 1183, 1232, 1282, 1332, 1383, 1434]
private theorem cMF_projectionUG257_77_77_28_28 : cFastB 77 77 28 334 77 77 = 1450 := by decide +kernel
private theorem root_projectionUG257_77_77_28_28 : Nat.sqrt 1450 = 38 := by decide +kernel
private theorem cm_projectionUG257_77_77_28_28 : buildCMid 77 77 28 334 (nmin (257 + 1) 77) 0 = cML_projectionUG257_77_77_28_28 := by decide +kernel
private theorem rl_projectionUG257_77_77_28_28 : buildRInf 28 1450 200 1 = rIL_projectionUG257_77_77_28_28 := by decide +kernel
private theorem projectionUG257_77_77_28_28_0 : pluckerChunk 257 77 77 28 334 28 38 cML_projectionUG257_77_77_28_28 rIL_projectionUG257_77_77_28_28 1450 26 385 0 0 = (376698, 11612334) := by decide +kernel
private theorem projectionUG257_77_77_28_28_1 : pluckerChunk 257 77 77 28 334 28 38 cML_projectionUG257_77_77_28_28 rIL_projectionUG257_77_77_28_28 1450 26 359 376698 11612334 = (2626686, 86742447) := by decide +kernel
private theorem projectionUG257_77_77_28_28_2 : pluckerChunk 257 77 77 28 334 28 38 cML_projectionUG257_77_77_28_28 rIL_projectionUG257_77_77_28_28 1450 26 333 2626686 86742447 = (7956275, 282998400) := by decide +kernel
private theorem projectionUG257_77_77_28_28_3 : pluckerChunk 257 77 77 28 334 28 38 cML_projectionUG257_77_77_28_28 rIL_projectionUG257_77_77_28_28 1450 26 307 7956275 282998400 = (14280775, 611189968) := by decide +kernel
private theorem projectionUG257_77_77_28_28_4 : pluckerChunk 257 77 77 28 334 28 38 cML_projectionUG257_77_77_28_28 rIL_projectionUG257_77_77_28_28 1450 26 281 14280775 611189968 = (19627805, 1027358253) := by decide +kernel
private theorem projectionUG257_77_77_28_28_5 : pluckerChunk 257 77 77 28 334 28 38 cML_projectionUG257_77_77_28_28 rIL_projectionUG257_77_77_28_28 1450 26 255 19627805 1027358253 = (23994635, 1480932998) := by decide +kernel
private theorem projectionUG257_77_77_28_28_6 : pluckerChunk 257 77 77 28 334 28 38 cML_projectionUG257_77_77_28_28 rIL_projectionUG257_77_77_28_28 1450 26 229 23994635 1480932998 = (27381265, 1920943803) := by decide +kernel
private theorem projectionUG257_77_77_28_28_7 : pluckerChunk 257 77 77 28 334 28 38 cML_projectionUG257_77_77_28_28 rIL_projectionUG257_77_77_28_28 1450 26 203 27381265 1920943803 = (29787695, 2296420268) := by decide +kernel
private theorem projectionUG257_77_77_28_28_8 : pluckerChunk 257 77 77 28 334 28 38 cML_projectionUG257_77_77_28_28 rIL_projectionUG257_77_77_28_28 1450 26 177 29787695 2296420268 = (31213964, 2556393410) := by decide +kernel
private theorem projectionUG257_77_77_28_28_9 : pluckerChunk 257 77 77 28 334 28 38 cML_projectionUG257_77_77_28_28 rIL_projectionUG257_77_77_28_28 1450 26 151 31213964 2556393410 = (31717674, 2661621876) := by decide +kernel
private theorem projectionUG257_77_77_28_28_10 : pluckerChunk 257 77 77 28 334 28 38 cML_projectionUG257_77_77_28_28 rIL_projectionUG257_77_77_28_28 1450 26 125 31717674 2661621876 = (31747370, 2668603700) := by decide +kernel
private theorem projectionUG257_77_77_28_28_11 : pluckerChunk 257 77 77 28 334 28 38 cML_projectionUG257_77_77_28_28 rIL_projectionUG257_77_77_28_28 1450 26 99 31747370 2668603700 = (31747370, 2668603700) := by decide +kernel
private theorem projectionUG257_77_77_28_28_12 : pluckerChunk 257 77 77 28 334 28 38 cML_projectionUG257_77_77_28_28 rIL_projectionUG257_77_77_28_28 1450 26 73 31747370 2668603700 = (31747370, 2668603700) := by decide +kernel
private theorem projectionUG257_77_77_28_28_13 : pluckerChunk 257 77 77 28 334 28 38 cML_projectionUG257_77_77_28_28 rIL_projectionUG257_77_77_28_28 1450 26 47 31747370 2668603700 = (31747370, 2668603700) := by decide +kernel
private theorem projectionUG257_77_77_28_28_14 : pluckerChunk 257 77 77 28 334 28 38 cML_projectionUG257_77_77_28_28 rIL_projectionUG257_77_77_28_28 1450 26 21 31747370 2668603700 = (31747370, 2668603700) := by decide +kernel
private theorem projectionUG257_77_77_28_28_15 : pluckerChunk 257 77 77 28 334 28 38 cML_projectionUG257_77_77_28_28 rIL_projectionUG257_77_77_28_28 1450 21 0 31747370 2668603700 = (31747370, 2668603700) := by decide +kernel
theorem projectionUG257_77_77_28_28 : pluckerUGFast 257 77 77 28 334 28 = (31747370, 2668603700) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG257_77_77_28_28 root_projectionUG257_77_77_28_28 cm_projectionUG257_77_77_28_28 rl_projectionUG257_77_77_28_28
  rw [show 77 + 334 = 26 + 385 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_28_0]
  rw [show 385 = 26 + 359 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_28_1]
  rw [show 359 = 26 + 333 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_28_2]
  rw [show 333 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_28_3]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_28_4]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_28_5]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_28_6]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_28_7]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_28_8]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_28_9]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_28_10]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_28_11]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_28_12]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_28_13]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_28_14]
  exact projectionUG257_77_77_28_28_15
private def cML_projectionUG257_77_77_28_36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 696, 725, 754, 783, 812, 841, 870, 899, 928, 957, 986, 1015, 1044, 1072, 1099, 1125, 1150, 1174, 1197, 1219, 1240, 1260, 1279, 1297, 1314, 1330, 1345, 1359, 1372, 1384, 1395, 1405, 1414, 1422, 1429, 1435, 1440, 1444, 1447, 1449]
private def rIL_projectionUG257_77_77_28_36 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1082, 1138, 1194, 1251, 1308, 1366, 1424]
private theorem cMF_projectionUG257_77_77_28_36 : cFastB 77 77 28 334 77 77 = 1450 := by decide +kernel
private theorem root_projectionUG257_77_77_28_36 : Nat.sqrt 1450 = 38 := by decide +kernel
private theorem cm_projectionUG257_77_77_28_36 : buildCMid 77 77 28 334 (nmin (257 + 1) 77) 0 = cML_projectionUG257_77_77_28_36 := by decide +kernel
private theorem rl_projectionUG257_77_77_28_36 : buildRInf 36 1450 200 1 = rIL_projectionUG257_77_77_28_36 := by decide +kernel
private theorem projectionUG257_77_77_28_36_0 : pluckerChunk 257 77 77 28 334 36 38 cML_projectionUG257_77_77_28_36 rIL_projectionUG257_77_77_28_36 1450 26 385 0 0 = (362866, 14089046) := by decide +kernel
private theorem projectionUG257_77_77_28_36_1 : pluckerChunk 257 77 77 28 334 36 38 cML_projectionUG257_77_77_28_36 rIL_projectionUG257_77_77_28_36 1450 26 359 362866 14089046 = (2524662, 103576047) := by decide +kernel
private theorem projectionUG257_77_77_28_36_2 : pluckerChunk 257 77 77 28 334 36 38 cML_projectionUG257_77_77_28_36 rIL_projectionUG257_77_77_28_36 1450 26 333 2524662 103576047 = (7627995, 332387400) := by decide +kernel
private theorem projectionUG257_77_77_28_36_3 : pluckerChunk 257 77 77 28 334 36 38 cML_projectionUG257_77_77_28_36 rIL_projectionUG257_77_77_28_36 1450 26 307 7627995 332387400 = (13636116, 694737326) := by decide +kernel
private theorem projectionUG257_77_77_28_36_4 : pluckerChunk 257 77 77 28 334 36 38 cML_projectionUG257_77_77_28_36 rIL_projectionUG257_77_77_28_36 1450 26 281 13636116 694737326 = (18663892, 1128882609) := by decide +kernel
private theorem projectionUG257_77_77_28_36_5 : pluckerChunk 257 77 77 28 334 36 38 cML_projectionUG257_77_77_28_36 rIL_projectionUG257_77_77_28_36 1450 26 255 18663892 1128882609 = (22711468, 1583833144) := by decide +kernel
private theorem projectionUG257_77_77_28_36_6 : pluckerChunk 257 77 77 28 334 36 38 cML_projectionUG257_77_77_28_36 rIL_projectionUG257_77_77_28_36 1450 26 229 22711468 1583833144 = (25778844, 2008618531) := by decide +kernel
private theorem projectionUG257_77_77_28_36_7 : pluckerChunk 257 77 77 28 334 36 38 cML_projectionUG257_77_77_28_36 rIL_projectionUG257_77_77_28_36 1450 26 203 25778844 2008618531 = (27866020, 2352268370) := by decide +kernel
private theorem projectionUG257_77_77_28_36_8 : pluckerChunk 257 77 77 28 334 36 38 cML_projectionUG257_77_77_28_36 rIL_projectionUG257_77_77_28_36 1450 26 177 27866020 2352268370 = (28974781, 2564117159) := by decide +kernel
private theorem projectionUG257_77_77_28_36_9 : pluckerChunk 257 77 77 28 334 36 38 cML_projectionUG257_77_77_28_36 rIL_projectionUG257_77_77_28_36 1450 26 151 28974781 2564117159 = (29244361, 2622833975) := by decide +kernel
private theorem projectionUG257_77_77_28_36_10 : pluckerChunk 257 77 77 28 334 36 38 cML_projectionUG257_77_77_28_36 rIL_projectionUG257_77_77_28_36 1450 26 125 29244361 2622833975 = (29245907, 2623215882) := by decide +kernel
private theorem projectionUG257_77_77_28_36_11 : pluckerChunk 257 77 77 28 334 36 38 cML_projectionUG257_77_77_28_36 rIL_projectionUG257_77_77_28_36 1450 26 99 29245907 2623215882 = (29245907, 2623215882) := by decide +kernel
private theorem projectionUG257_77_77_28_36_12 : pluckerChunk 257 77 77 28 334 36 38 cML_projectionUG257_77_77_28_36 rIL_projectionUG257_77_77_28_36 1450 26 73 29245907 2623215882 = (29245907, 2623215882) := by decide +kernel
private theorem projectionUG257_77_77_28_36_13 : pluckerChunk 257 77 77 28 334 36 38 cML_projectionUG257_77_77_28_36 rIL_projectionUG257_77_77_28_36 1450 26 47 29245907 2623215882 = (29245907, 2623215882) := by decide +kernel
private theorem projectionUG257_77_77_28_36_14 : pluckerChunk 257 77 77 28 334 36 38 cML_projectionUG257_77_77_28_36 rIL_projectionUG257_77_77_28_36 1450 26 21 29245907 2623215882 = (29245907, 2623215882) := by decide +kernel
private theorem projectionUG257_77_77_28_36_15 : pluckerChunk 257 77 77 28 334 36 38 cML_projectionUG257_77_77_28_36 rIL_projectionUG257_77_77_28_36 1450 21 0 29245907 2623215882 = (29245907, 2623215882) := by decide +kernel
theorem projectionUG257_77_77_28_36 : pluckerUGFast 257 77 77 28 334 36 = (29245907, 2623215882) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG257_77_77_28_36 root_projectionUG257_77_77_28_36 cm_projectionUG257_77_77_28_36 rl_projectionUG257_77_77_28_36
  rw [show 77 + 334 = 26 + 385 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_36_0]
  rw [show 385 = 26 + 359 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_36_1]
  rw [show 359 = 26 + 333 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_36_2]
  rw [show 333 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_36_3]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_36_4]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_36_5]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_36_6]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_36_7]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_36_8]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_36_9]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_36_10]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_36_11]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_36_12]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_36_13]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_36_14]
  exact projectionUG257_77_77_28_36_15
private def cML_projectionUG257_77_77_28_38 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 696, 725, 754, 783, 812, 841, 870, 899, 928, 957, 986, 1015, 1044, 1072, 1099, 1125, 1150, 1174, 1197, 1219, 1240, 1260, 1279, 1297, 1314, 1330, 1345, 1359, 1372, 1384, 1395, 1405, 1414, 1422, 1429, 1435, 1440, 1444, 1447, 1449]
private def rIL_projectionUG257_77_77_28_38 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1199, 1258, 1317, 1377, 1437]
private theorem cMF_projectionUG257_77_77_28_38 : cFastB 77 77 28 334 77 77 = 1450 := by decide +kernel
private theorem root_projectionUG257_77_77_28_38 : Nat.sqrt 1450 = 38 := by decide +kernel
private theorem cm_projectionUG257_77_77_28_38 : buildCMid 77 77 28 334 (nmin (257 + 1) 77) 0 = cML_projectionUG257_77_77_28_38 := by decide +kernel
private theorem rl_projectionUG257_77_77_28_38 : buildRInf 38 1450 200 1 = rIL_projectionUG257_77_77_28_38 := by decide +kernel
private theorem projectionUG257_77_77_28_38_0 : pluckerChunk 257 77 77 28 334 38 38 cML_projectionUG257_77_77_28_38 rIL_projectionUG257_77_77_28_38 1450 26 385 0 0 = (359408, 14673644) := by decide +kernel
private theorem projectionUG257_77_77_28_38_1 : pluckerChunk 257 77 77 28 334 38 38 cML_projectionUG257_77_77_28_38 rIL_projectionUG257_77_77_28_38 1450 26 359 359408 14673644 = (2499156, 107529387) := by decide +kernel
private theorem projectionUG257_77_77_28_38_2 : pluckerChunk 257 77 77 28 334 38 38 cML_projectionUG257_77_77_28_38 rIL_projectionUG257_77_77_28_38 1450 26 333 2499156 107529387 = (7545925, 343913950) := by decide +kernel
private theorem projectionUG257_77_77_28_38_3 : pluckerChunk 257 77 77 28 334 38 38 cML_projectionUG257_77_77_28_38 rIL_projectionUG257_77_77_28_38 1450 26 307 7545925 343913950 = (13477457, 713721872) := by decide +kernel
private theorem projectionUG257_77_77_28_38_4 : pluckerChunk 257 77 77 28 334 38 38 cML_projectionUG257_77_77_28_38 rIL_projectionUG257_77_77_28_38 1450 26 281 13477457 713721872 = (18428559, 1151348685) := by decide +kernel
private theorem projectionUG257_77_77_28_38_5 : pluckerChunk 257 77 77 28 334 38 38 cML_projectionUG257_77_77_28_38 rIL_projectionUG257_77_77_28_38 1450 26 255 18428559 1151348685 = (22399461, 1605793702) := by decide +kernel
private theorem projectionUG257_77_77_28_38_6 : pluckerChunk 257 77 77 28 334 38 38 cML_projectionUG257_77_77_28_38 rIL_projectionUG257_77_77_28_38 1450 26 229 22399461 1605793702 = (25390163, 2026086523) := by decide +kernel
private theorem projectionUG257_77_77_28_38_7 : pluckerChunk 257 77 77 28 334 38 38 cML_projectionUG257_77_77_28_38 rIL_projectionUG257_77_77_28_38 1450 26 203 25390163 2026086523 = (27400665, 2361256748) := by decide +kernel
private theorem projectionUG257_77_77_28_38_8 : pluckerChunk 257 77 77 28 334 38 38 cML_projectionUG257_77_77_28_38 rIL_projectionUG257_77_77_28_38 1450 26 177 27400665 2361256748 = (28434131, 2560894240) := by decide +kernel
private theorem projectionUG257_77_77_28_38_9 : pluckerChunk 257 77 77 28 334 38 38 cML_projectionUG257_77_77_28_38 rIL_projectionUG257_77_77_28_38 1450 26 151 28434131 2560894240 = (28657678, 2610036279) := by decide +kernel
private theorem projectionUG257_77_77_28_38_10 : pluckerChunk 257 77 77 28 334 38 38 cML_projectionUG257_77_77_28_38 rIL_projectionUG257_77_77_28_38 1450 26 125 28657678 2610036279 = (28657996, 2610116001) := by decide +kernel
private theorem projectionUG257_77_77_28_38_11 : pluckerChunk 257 77 77 28 334 38 38 cML_projectionUG257_77_77_28_38 rIL_projectionUG257_77_77_28_38 1450 26 99 28657996 2610116001 = (28657996, 2610116001) := by decide +kernel
private theorem projectionUG257_77_77_28_38_12 : pluckerChunk 257 77 77 28 334 38 38 cML_projectionUG257_77_77_28_38 rIL_projectionUG257_77_77_28_38 1450 26 73 28657996 2610116001 = (28657996, 2610116001) := by decide +kernel
private theorem projectionUG257_77_77_28_38_13 : pluckerChunk 257 77 77 28 334 38 38 cML_projectionUG257_77_77_28_38 rIL_projectionUG257_77_77_28_38 1450 26 47 28657996 2610116001 = (28657996, 2610116001) := by decide +kernel
private theorem projectionUG257_77_77_28_38_14 : pluckerChunk 257 77 77 28 334 38 38 cML_projectionUG257_77_77_28_38 rIL_projectionUG257_77_77_28_38 1450 26 21 28657996 2610116001 = (28657996, 2610116001) := by decide +kernel
private theorem projectionUG257_77_77_28_38_15 : pluckerChunk 257 77 77 28 334 38 38 cML_projectionUG257_77_77_28_38 rIL_projectionUG257_77_77_28_38 1450 21 0 28657996 2610116001 = (28657996, 2610116001) := by decide +kernel
theorem projectionUG257_77_77_28_38 : pluckerUGFast 257 77 77 28 334 38 = (28657996, 2610116001) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG257_77_77_28_38 root_projectionUG257_77_77_28_38 cm_projectionUG257_77_77_28_38 rl_projectionUG257_77_77_28_38
  rw [show 77 + 334 = 26 + 385 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_38_0]
  rw [show 385 = 26 + 359 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_38_1]
  rw [show 359 = 26 + 333 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_38_2]
  rw [show 333 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_38_3]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_38_4]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_38_5]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_38_6]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_38_7]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_38_8]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_38_9]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_38_10]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_38_11]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_38_12]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_38_13]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, projectionUG257_77_77_28_38_14]
  exact projectionUG257_77_77_28_38_15
theorem projectionStats267_79_75_30 : triStatsFast 267 79 75 30 = (352265, 53725410, 17573415) := by decide +kernel

private theorem projectionRank195_267_79_75_30_0 : triRankChunk 195 79 75 30 70 198 0 = 464409 := by decide +kernel
private theorem projectionRank195_267_79_75_30_1 : triRankChunk 195 79 75 30 70 128 464409 = 4556219 := by decide +kernel
private theorem projectionRank195_267_79_75_30_2 : triRankChunk 195 79 75 30 70 58 4556219 = 15396707 := by decide +kernel
private theorem projectionRank195_267_79_75_30_3 : triRankChunk 195 79 75 30 58 0 15396707 = 20061929 := by decide +kernel
theorem projectionRank195_267_79_75_30 : triRankFastB 195 267 79 75 30 = 20061929 := by
  apply triRankFastB_of_chunk
  rw [show 267 + 1 = 70 + 198 by decide, triRankChunk_add, Nat.zero_add, projectionRank195_267_79_75_30_0]
  rw [show 198 = 70 + 128 by decide, triRankChunk_add, Nat.zero_add, projectionRank195_267_79_75_30_1]
  rw [show 128 = 70 + 58 by decide, triRankChunk_add, Nat.zero_add, projectionRank195_267_79_75_30_2]
  exact projectionRank195_267_79_75_30_3
private def cML_projectionUG267_79_75_30_30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 806, 837, 868, 899, 930, 961, 992, 1023, 1054, 1085, 1115, 1144, 1172, 1199, 1225, 1250, 1274, 1297, 1319, 1340, 1360, 1379, 1397, 1414, 1430, 1445, 1459, 1472, 1484, 1495, 1505, 1514, 1522, 1529, 1535]
private def rIL_projectionUG267_79_75_30_30 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 767, 814, 861, 909, 957, 1006, 1055, 1105, 1155, 1206, 1257, 1309, 1361, 1414, 1467, 1521]
private theorem cMF_projectionUG267_79_75_30_30 : cFastB 79 75 30 346 75 79 = 1540 := by decide +kernel
private theorem root_projectionUG267_79_75_30_30 : Nat.sqrt 1540 = 39 := by decide +kernel
private theorem cm_projectionUG267_79_75_30_30 : buildCMid 79 75 30 346 (nmin (267 + 1) 75) 0 = cML_projectionUG267_79_75_30_30 := by decide +kernel
private theorem rl_projectionUG267_79_75_30_30 : buildRInf 30 1540 200 1 = rIL_projectionUG267_79_75_30_30 := by decide +kernel
private theorem projectionUG267_79_75_30_30_0 : pluckerChunk 267 79 75 30 346 30 39 cML_projectionUG267_79_75_30_30 rIL_projectionUG267_79_75_30_30 1540 26 399 0 0 = (390530, 12819610) := by decide +kernel
private theorem projectionUG267_79_75_30_30_1 : pluckerChunk 267 79 75 30 346 30 39 cML_projectionUG267_79_75_30_30 rIL_projectionUG267_79_75_30_30 1540 26 373 390530 12819610 = (2728710, 95563563) := by decide +kernel
private theorem projectionUG267_79_75_30_30_2 : pluckerChunk 267 79 75 30 346 30 39 cML_projectionUG267_79_75_30_30 rIL_projectionUG267_79_75_30_30 1540 26 347 2728710 95563563 = (8363725, 313068696) := by decide +kernel
private theorem projectionUG267_79_75_30_30_3 : pluckerChunk 267 79 75 30 346 30 39 cML_projectionUG267_79_75_30_30 rIL_projectionUG267_79_75_30_30 1540 26 321 8363725 313068696 = (15428666, 682758219) := by decide +kernel
private theorem projectionUG267_79_75_30_30_4 : pluckerChunk 267 79 75 30 346 30 39 cML_projectionUG267_79_75_30_30 rIL_projectionUG267_79_75_30_30 1540 26 295 15428666 682758219 = (21459886, 1154755914) := by decide +kernel
private theorem projectionUG267_79_75_30_30_5 : pluckerChunk 267 79 75 30 346 30 39 cML_projectionUG267_79_75_30_30 rIL_projectionUG267_79_75_30_30 1540 26 269 21459886 1154755914 = (26450066, 1675178869) := by decide +kernel
private theorem projectionUG267_79_75_30_30_6 : pluckerChunk 267 79 75 30 346 30 39 cML_projectionUG267_79_75_30_30 rIL_projectionUG267_79_75_30_30 1540 26 243 26450066 1675178869 = (30399206, 2189893004) := by decide +kernel
private theorem projectionUG267_79_75_30_30_7 : pluckerChunk 267 79 75 30 346 30 39 cML_projectionUG267_79_75_30_30 rIL_projectionUG267_79_75_30_30 1540 26 217 30399206 2189893004 = (33307306, 2644764239) := by decide +kernel
private theorem projectionUG267_79_75_30_30_8 : pluckerChunk 267 79 75 30 346 30 39 cML_projectionUG267_79_75_30_30 rIL_projectionUG267_79_75_30_30 1540 26 191 33307306 2644764239 = (35174366, 2985658489) := by decide +kernel
private theorem projectionUG267_79_75_30_30_9 : pluckerChunk 267 79 75 30 346 30 39 cML_projectionUG267_79_75_30_30 rIL_projectionUG267_79_75_30_30 1540 26 165 35174366 2985658489 = (36017876, 3162004207) := by decide +kernel
private theorem projectionUG267_79_75_30_30_10 : pluckerChunk 267 79 75 30 346 30 39 cML_projectionUG267_79_75_30_30 rIL_projectionUG267_79_75_30_30 1540 26 139 36017876 3162004207 = (36140786, 3190926437) := by decide +kernel
private theorem projectionUG267_79_75_30_30_11 : pluckerChunk 267 79 75 30 346 30 39 cML_projectionUG267_79_75_30_30 rIL_projectionUG267_79_75_30_30 1540 26 113 36140786 3190926437 = (36140786, 3190926437) := by decide +kernel
private theorem projectionUG267_79_75_30_30_12 : pluckerChunk 267 79 75 30 346 30 39 cML_projectionUG267_79_75_30_30 rIL_projectionUG267_79_75_30_30 1540 26 87 36140786 3190926437 = (36140786, 3190926437) := by decide +kernel
private theorem projectionUG267_79_75_30_30_13 : pluckerChunk 267 79 75 30 346 30 39 cML_projectionUG267_79_75_30_30 rIL_projectionUG267_79_75_30_30 1540 26 61 36140786 3190926437 = (36140786, 3190926437) := by decide +kernel
private theorem projectionUG267_79_75_30_30_14 : pluckerChunk 267 79 75 30 346 30 39 cML_projectionUG267_79_75_30_30 rIL_projectionUG267_79_75_30_30 1540 26 35 36140786 3190926437 = (36140786, 3190926437) := by decide +kernel
private theorem projectionUG267_79_75_30_30_15 : pluckerChunk 267 79 75 30 346 30 39 cML_projectionUG267_79_75_30_30 rIL_projectionUG267_79_75_30_30 1540 26 9 36140786 3190926437 = (36140786, 3190926437) := by decide +kernel
private theorem projectionUG267_79_75_30_30_16 : pluckerChunk 267 79 75 30 346 30 39 cML_projectionUG267_79_75_30_30 rIL_projectionUG267_79_75_30_30 1540 9 0 36140786 3190926437 = (36140786, 3190926437) := by decide +kernel
theorem projectionUG267_79_75_30_30 : pluckerUGFast 267 79 75 30 346 30 = (36140786, 3190926437) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG267_79_75_30_30 root_projectionUG267_79_75_30_30 cm_projectionUG267_79_75_30_30 rl_projectionUG267_79_75_30_30
  rw [show 79 + 346 = 26 + 399 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_30_0]
  rw [show 399 = 26 + 373 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_30_1]
  rw [show 373 = 26 + 347 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_30_2]
  rw [show 347 = 26 + 321 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_30_3]
  rw [show 321 = 26 + 295 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_30_4]
  rw [show 295 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_30_5]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_30_6]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_30_7]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_30_8]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_30_9]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_30_10]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_30_11]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_30_12]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_30_13]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_30_14]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_30_15]
  exact projectionUG267_79_75_30_30_16
private def cML_projectionUG267_79_75_30_75 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 806, 837, 868, 899, 930, 961, 992, 1023, 1054, 1085, 1115, 1144, 1172, 1199, 1225, 1250, 1274, 1297, 1319, 1340, 1360, 1379, 1397, 1414, 1430, 1445, 1459, 1472, 1484, 1495, 1505, 1514, 1522, 1529, 1535]
private def rIL_projectionUG267_79_75_30_75 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200, 1261, 1323, 1387, 1452, 1519]
private theorem cMF_projectionUG267_79_75_30_75 : cFastB 79 75 30 346 75 79 = 1540 := by decide +kernel
private theorem root_projectionUG267_79_75_30_75 : Nat.sqrt 1540 = 39 := by decide +kernel
private theorem cm_projectionUG267_79_75_30_75 : buildCMid 79 75 30 346 (nmin (267 + 1) 75) 0 = cML_projectionUG267_79_75_30_75 := by decide +kernel
private theorem rl_projectionUG267_79_75_30_75 : buildRInf 75 1540 200 1 = rIL_projectionUG267_79_75_30_75 := by decide +kernel
private theorem projectionUG267_79_75_30_75_0 : pluckerChunk 267 79 75 30 346 75 39 cML_projectionUG267_79_75_30_75 rIL_projectionUG267_79_75_30_75 1540 26 399 0 0 = (312725, 24339160) := by decide +kernel
private theorem projectionUG267_79_75_30_75_1 : pluckerChunk 267 79 75 30 346 75 39 cML_projectionUG267_79_75_30_75 rIL_projectionUG267_79_75_30_75 1540 26 373 312725 24339160 = (2154825, 172462128) := by decide +kernel
private theorem projectionUG267_79_75_30_75_2 : pluckerChunk 267 79 75 30 346 75 39 cML_projectionUG267_79_75_30_75 rIL_projectionUG267_79_75_30_75 1540 26 347 2154825 172462128 = (6500127, 536051864) := by decide +kernel
private theorem projectionUG267_79_75_30_75_3 : pluckerChunk 267 79 75 30 346 75 39 cML_projectionUG267_79_75_30_75 rIL_projectionUG267_79_75_30_75 1540 26 321 6500127 536051864 = (11750016, 1049277798) := by decide +kernel
private theorem projectionUG267_79_75_30_75_4 : pluckerChunk 267 79 75 30 346 75 39 cML_projectionUG267_79_75_30_75 rIL_projectionUG267_79_75_30_75 1540 26 295 11750016 1049277798 = (15962484, 1570757471) := by decide +kernel
private theorem projectionUG267_79_75_30_75_5 : pluckerChunk 267 79 75 30 346 75 39 cML_projectionUG267_79_75_30_75 rIL_projectionUG267_79_75_30_75 1540 26 269 15962484 1570757471 = (19133912, 2046087300) := by decide +kernel
private theorem projectionUG267_79_75_30_75_6 : pluckerChunk 267 79 75 30 346 75 39 cML_projectionUG267_79_75_30_75 rIL_projectionUG267_79_75_30_75 1540 26 243 19133912 2046087300 = (21264300, 2421133205) := by decide +kernel
private theorem projectionUG267_79_75_30_75_7 : pluckerChunk 267 79 75 30 346 75 39 cML_projectionUG267_79_75_30_75 rIL_projectionUG267_79_75_30_75 1540 26 217 21264300 2421133205 = (22357744, 2642544643) := by decide +kernel
private theorem projectionUG267_79_75_30_75_8 : pluckerChunk 267 79 75 30 346 75 39 cML_projectionUG267_79_75_30_75 rIL_projectionUG267_79_75_30_75 1540 26 191 22357744 2642544643 = (22596437, 2697253528) := by decide +kernel
private theorem projectionUG267_79_75_30_75_9 : pluckerChunk 267 79 75 30 346 75 39 cML_projectionUG267_79_75_30_75 rIL_projectionUG267_79_75_30_75 1540 26 165 22596437 2697253528 = (22596829, 2697355534) := by decide +kernel
private theorem projectionUG267_79_75_30_75_10 : pluckerChunk 267 79 75 30 346 75 39 cML_projectionUG267_79_75_30_75 rIL_projectionUG267_79_75_30_75 1540 26 139 22596829 2697355534 = (22596829, 2697355534) := by decide +kernel
private theorem projectionUG267_79_75_30_75_11 : pluckerChunk 267 79 75 30 346 75 39 cML_projectionUG267_79_75_30_75 rIL_projectionUG267_79_75_30_75 1540 26 113 22596829 2697355534 = (22596829, 2697355534) := by decide +kernel
private theorem projectionUG267_79_75_30_75_12 : pluckerChunk 267 79 75 30 346 75 39 cML_projectionUG267_79_75_30_75 rIL_projectionUG267_79_75_30_75 1540 26 87 22596829 2697355534 = (22596829, 2697355534) := by decide +kernel
private theorem projectionUG267_79_75_30_75_13 : pluckerChunk 267 79 75 30 346 75 39 cML_projectionUG267_79_75_30_75 rIL_projectionUG267_79_75_30_75 1540 26 61 22596829 2697355534 = (22596829, 2697355534) := by decide +kernel
private theorem projectionUG267_79_75_30_75_14 : pluckerChunk 267 79 75 30 346 75 39 cML_projectionUG267_79_75_30_75 rIL_projectionUG267_79_75_30_75 1540 26 35 22596829 2697355534 = (22596829, 2697355534) := by decide +kernel
private theorem projectionUG267_79_75_30_75_15 : pluckerChunk 267 79 75 30 346 75 39 cML_projectionUG267_79_75_30_75 rIL_projectionUG267_79_75_30_75 1540 26 9 22596829 2697355534 = (22596829, 2697355534) := by decide +kernel
private theorem projectionUG267_79_75_30_75_16 : pluckerChunk 267 79 75 30 346 75 39 cML_projectionUG267_79_75_30_75 rIL_projectionUG267_79_75_30_75 1540 9 0 22596829 2697355534 = (22596829, 2697355534) := by decide +kernel
theorem projectionUG267_79_75_30_75 : pluckerUGFast 267 79 75 30 346 75 = (22596829, 2697355534) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG267_79_75_30_75 root_projectionUG267_79_75_30_75 cm_projectionUG267_79_75_30_75 rl_projectionUG267_79_75_30_75
  rw [show 79 + 346 = 26 + 399 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_75_0]
  rw [show 399 = 26 + 373 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_75_1]
  rw [show 373 = 26 + 347 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_75_2]
  rw [show 347 = 26 + 321 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_75_3]
  rw [show 321 = 26 + 295 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_75_4]
  rw [show 295 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_75_5]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_75_6]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_75_7]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_75_8]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_75_9]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_75_10]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_75_11]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_75_12]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_75_13]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_75_14]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, projectionUG267_79_75_30_75_15]
  exact projectionUG267_79_75_30_75_16

end Koala7000.MiddleBanks
