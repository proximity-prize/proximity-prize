import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet1 : Device := ⟨⟨195, 267, 79, 75, 30, 75, 645⟩, 20000000, 30⟩

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 806, 837, 868, 899, 930, 961, 992, 1023, 1054, 1085, 1115, 1144, 1172, 1199, 1225, 1250, 1274, 1297, 1319, 1340, 1360, 1379, 1397, 1414, 1430, 1445, 1459, 1472, 1484, 1495, 1505, 1514, 1522, 1529, 1535]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 767, 814, 861, 909, 957, 1006, 1055, 1105, 1155, 1206, 1257, 1309, 1361, 1414, 1467, 1521]
private theorem hMF_z1 : cFastB 79 75 30 346 75 79 = 1540 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 1540 = 39 := by decide +kernel
private theorem hML_z1 : buildCMid 79 75 30 346 (nmin (267 + 1) 75) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 30 1540 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 267 79 75 30 346 30 39 cML_z1 rIL_z1 1540 40 385 0 0 = (1305801, 44401257) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 267 79 75 30 346 30 39 cML_z1 rIL_z1 1540 40 345 1305801 44401257 = (8938502, 336693366) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 267 79 75 30 346 30 39 cML_z1 rIL_z1 1540 40 305 8938502 336693366 = (19263386, 964530739) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 267 79 75 30 346 30 39 cML_z1 rIL_z1 1540 40 265 19263386 964530739 = (27125386, 1756092439) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 267 79 75 30 346 30 39 cML_z1 rIL_z1 1540 40 225 27125386 1756092439 = (32523386, 2514430139) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 267 79 75 30 346 30 39 cML_z1 rIL_z1 1540 40 185 32523386 2514430139 = (35457391, 3042423542) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 267 79 75 30 346 30 39 cML_z1 rIL_z1 1540 40 145 35457391 3042423542 = (36140060, 3190738396) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 267 79 75 30 346 30 39 cML_z1 rIL_z1 1540 40 105 36140060 3190738396 = (36140786, 3190926437) := by decide +kernel
private theorem hPK_z1_8 : pluckerChunk 267 79 75 30 346 30 39 cML_z1 rIL_z1 1540 40 65 36140786 3190926437 = (36140786, 3190926437) := by decide +kernel
private theorem hPK_z1_9 : pluckerChunk 267 79 75 30 346 30 39 cML_z1 rIL_z1 1540 40 25 36140786 3190926437 = (36140786, 3190926437) := by decide +kernel
private theorem hPK_z1_10 : pluckerChunk 267 79 75 30 346 30 39 cML_z1 rIL_z1 1540 25 0 36140786 3190926437 = (36140786, 3190926437) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 267 79 75 30 346 30 = (36140786, 3190926437) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 79 + 346 = 40 + 385 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 385 = 40 + 345 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 345 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_7]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_8]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_9]
  exact hPK_z1_10
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 806, 837, 868, 899, 930, 961, 992, 1023, 1054, 1085, 1115, 1144, 1172, 1199, 1225, 1250, 1274, 1297, 1319, 1340, 1360, 1379, 1397, 1414, 1430, 1445, 1459, 1472, 1484, 1495, 1505, 1514, 1522, 1529, 1535]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200, 1261, 1323, 1387, 1452, 1519]
private theorem hMF_v1 : cFastB 79 75 30 346 75 79 = 1540 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 1540 = 39 := by decide +kernel
private theorem hML_v1 : buildCMid 79 75 30 346 (nmin (267 + 1) 75) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 75 1540 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 267 79 75 30 = (352265, 53725410, 17573415) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 195 79 75 30 80 188 0 = 724926 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 195 79 75 30 80 108 724926 = 6943664 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 195 79 75 30 80 28 6943664 = 19352444 := by decide +kernel
private theorem hTR_v1_3 : triRankChunk 195 79 75 30 28 0 19352444 = 20061929 := by decide +kernel
private theorem hTR_v1 : triRankFastB 195 267 79 75 30 = 20061929 := by
  apply triRankFastB_of_chunk
  rw [show 267 + 1 = 80 + 188 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 188 = 80 + 108 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  rw [show 108 = 80 + 28 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_2]
  exact hTR_v1_3
private theorem hPK_v1_0 : pluckerChunk 267 79 75 30 346 75 39 cML_v1 rIL_v1 1540 40 385 0 0 = (1038051, 82017297) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 267 79 75 30 346 75 39 cML_v1 rIL_v1 1540 40 345 1038051 82017297 = (6937291, 573786021) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 267 79 75 30 346 75 39 cML_v1 rIL_v1 1540 40 305 6937291 573786021 = (14465504, 1372693086) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 267 79 75 30 346 75 39 cML_v1 rIL_v1 1540 40 265 14465504 1372693086 = (19529424, 2111669226) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 267 79 75 30 346 75 39 cML_v1 rIL_v1 1540 40 225 19529424 2111669226 = (22129600, 2593614490) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 267 79 75 30 346 75 39 cML_v1 rIL_v1 1540 40 185 22129600 2593614490 = (22596829, 2697355534) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 267 79 75 30 346 75 39 cML_v1 rIL_v1 1540 40 145 22596829 2697355534 = (22596829, 2697355534) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 267 79 75 30 346 75 39 cML_v1 rIL_v1 1540 40 105 22596829 2697355534 = (22596829, 2697355534) := by decide +kernel
private theorem hPK_v1_8 : pluckerChunk 267 79 75 30 346 75 39 cML_v1 rIL_v1 1540 40 65 22596829 2697355534 = (22596829, 2697355534) := by decide +kernel
private theorem hPK_v1_9 : pluckerChunk 267 79 75 30 346 75 39 cML_v1 rIL_v1 1540 40 25 22596829 2697355534 = (22596829, 2697355534) := by decide +kernel
private theorem hPK_v1_10 : pluckerChunk 267 79 75 30 346 75 39 cML_v1 rIL_v1 1540 25 0 22596829 2697355534 = (22596829, 2697355534) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 267 79 75 30 346 75 = (22596829, 2697355534) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 79 + 346 = 40 + 385 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 385 = 40 + 345 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 345 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_7]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_8]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_9]
  exact hPK_v1_10

theorem entry1_2031 : proved 2031 2600 sheet1 := by
  change skewCheck 2031 2600 20000000 30 ⟨195, 267, 79, 75, 30, 75, 645⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

def sheet17 : Device := ⟨⟨138, 188, 60, 60, 26, 60, 188⟩, 499, 3⟩

private def cML_z17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 620, 645, 669, 692, 714, 735, 755, 774, 792, 809, 825, 840, 854, 867, 879, 890, 900, 909, 917, 924, 930, 935, 939, 942, 944]
private def rIL_z17 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943]
private theorem hMF_z17 : cFastB 60 60 26 248 60 60 = 945 := by decide +kernel
private theorem hsB_z17 : Nat.sqrt 945 = 30 := by decide +kernel
private theorem hML_z17 : buildCMid 60 60 26 248 (nmin (188 + 1) 60) 0 = cML_z17 := by decide +kernel
private theorem hRL_z17 : buildRInf 3 945 200 1 = rIL_z17 := by decide +kernel
private theorem hPK_z17_0 : pluckerChunk 188 60 60 26 248 3 30 cML_z17 rIL_z17 945 40 268 0 0 = (996401, 6987202) := by decide +kernel
private theorem hPK_z17_1 : pluckerChunk 188 60 60 26 248 3 30 cML_z17 rIL_z17 945 40 228 996401 6987202 = (5769628, 69709294) := by decide +kernel
private theorem hPK_z17_2 : pluckerChunk 188 60 60 26 248 3 30 cML_z17 rIL_z17 945 40 188 5769628 69709294 = (10283099, 243726314) := by decide +kernel
private theorem hPK_z17_3 : pluckerChunk 188 60 60 26 248 3 30 cML_z17 rIL_z17 945 40 148 10283099 243726314 = (13309359, 476999394) := by decide +kernel
private theorem hPK_z17_4 : pluckerChunk 188 60 60 26 248 3 30 cML_z17 rIL_z17 945 40 108 13309359 476999394 = (14826068, 651824398) := by decide +kernel
private theorem hPK_z17_5 : pluckerChunk 188 60 60 26 248 3 30 cML_z17 rIL_z17 945 40 68 14826068 651824398 = (15104968, 693373618) := by decide +kernel
private theorem hPK_z17_6 : pluckerChunk 188 60 60 26 248 3 30 cML_z17 rIL_z17 945 40 28 15104968 693373618 = (15104968, 693373618) := by decide +kernel
private theorem hPK_z17_7 : pluckerChunk 188 60 60 26 248 3 30 cML_z17 rIL_z17 945 28 0 15104968 693373618 = (15104968, 693373618) := by decide +kernel
private theorem hPK_z17 : pluckerUGFast 188 60 60 26 248 3 = (15104968, 693373618) := by
  apply pluckerUGFast_of_chunk hMF_z17 hsB_z17 hML_z17 hRL_z17
  rw [show 60 + 248 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_z17_0]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_z17_1]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_z17_2]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_z17_3]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_z17_4]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_z17_5]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_z17_6]
  exact hPK_z17_7
private def cML_v17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 620, 645, 669, 692, 714, 735, 755, 774, 792, 809, 825, 840, 854, 867, 879, 890, 900, 909, 917, 924, 930, 935, 939, 942, 944]
private def rIL_v17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem hMF_v17 : cFastB 60 60 26 248 60 60 = 945 := by decide +kernel
private theorem hsB_v17 : Nat.sqrt 945 = 30 := by decide +kernel
private theorem hML_v17 : buildCMid 60 60 26 248 (nmin (188 + 1) 60) 0 = cML_v17 := by decide +kernel
private theorem hRL_v17 : buildRInf 60 945 200 1 = rIL_v17 := by decide +kernel
private theorem hTS_v17 : triStatsFast 188 60 60 26 = (150255, 16300935, 5786361) := by decide +kernel
private theorem hTR_v17_0 : triRankChunk 138 60 60 26 80 109 0 = 773326 := by decide +kernel
private theorem hTR_v17_1 : triRankChunk 138 60 60 26 80 29 773326 = 5491299 := by decide +kernel
private theorem hTR_v17_2 : triRankChunk 138 60 60 26 29 0 5491299 = 6016773 := by decide +kernel
private theorem hTR_v17 : triRankFastB 138 188 60 60 26 = 6016773 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_v17_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_v17_1]
  exact hTR_v17_2
private theorem hPK_v17_0 : pluckerChunk 188 60 60 26 248 60 30 cML_v17 rIL_v17 945 40 268 0 0 = (657251, 42085636) := by decide +kernel
private theorem hPK_v17_1 : pluckerChunk 188 60 60 26 248 60 30 cML_v17 rIL_v17 945 40 228 657251 42085636 = (3502843, 248507483) := by decide +kernel
private theorem hPK_v17_2 : pluckerChunk 188 60 60 26 248 60 30 cML_v17 rIL_v17 945 40 188 3502843 248507483 = (5455663, 454827803) := by decide +kernel
private theorem hPK_v17_3 : pluckerChunk 188 60 60 26 248 60 30 cML_v17 rIL_v17 945 40 148 5455663 454827803 = (5962019, 526612114) := by decide +kernel
private theorem hPK_v17_4 : pluckerChunk 188 60 60 26 248 60 30 cML_v17 rIL_v17 945 40 108 5962019 526612114 = (5962381, 526677822) := by decide +kernel
private theorem hPK_v17_5 : pluckerChunk 188 60 60 26 248 60 30 cML_v17 rIL_v17 945 40 68 5962381 526677822 = (5962381, 526677822) := by decide +kernel
private theorem hPK_v17_6 : pluckerChunk 188 60 60 26 248 60 30 cML_v17 rIL_v17 945 40 28 5962381 526677822 = (5962381, 526677822) := by decide +kernel
private theorem hPK_v17_7 : pluckerChunk 188 60 60 26 248 60 30 cML_v17 rIL_v17 945 28 0 5962381 526677822 = (5962381, 526677822) := by decide +kernel
private theorem hPK_v17 : pluckerUGFast 188 60 60 26 248 60 = (5962381, 526677822) := by
  apply pluckerUGFast_of_chunk hMF_v17 hsB_v17 hML_v17 hRL_v17
  rw [show 60 + 248 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_v17_0]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_v17_1]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_v17_2]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_v17_3]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_v17_4]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_v17_5]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_v17_6]
  exact hPK_v17_7

theorem entry17_2031 : proved 2031 2600 sheet17 := by
  change skewCheck 2031 2600 499 3 ⟨138, 188, 60, 60, 26, 60, 188⟩ = true
  exact skewCheck_of_vals hTS_v17 hTR_v17 hPK_z17 hPK_v17 (by decide +kernel)

def sheet33 : Device := ⟨⟨96, 131, 40, 40, 18, 40, 211⟩, 374, 2⟩

private def cML_z33 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 284, 301, 317, 332, 346, 359, 371, 382, 392, 401, 409, 416, 422, 427, 431, 434, 436]
private def rIL_z33 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432]
private theorem hMF_z33 : cFastB 40 40 18 171 40 40 = 437 := by decide +kernel
private theorem hsB_z33 : Nat.sqrt 437 = 20 := by decide +kernel
private theorem hML_z33 : buildCMid 40 40 18 171 (nmin (131 + 1) 40) 0 = cML_z33 := by decide +kernel
private theorem hRL_z33 : buildRInf 2 437 200 1 = rIL_z33 := by decide +kernel
private theorem hPK_z33_0 : pluckerChunk 131 40 40 18 171 2 20 cML_z33 rIL_z33 437 40 171 0 0 = (662863, 4000540) := by decide +kernel
private theorem hPK_z33_1 : pluckerChunk 131 40 40 18 171 2 20 cML_z33 rIL_z33 437 40 131 662863 4000540 = (2250611, 36035676) := by decide +kernel
private theorem hPK_z33_2 : pluckerChunk 131 40 40 18 171 2 20 cML_z33 rIL_z33 437 40 91 2250611 36035676 = (3171191, 88197696) := by decide +kernel
private theorem hPK_z33_3 : pluckerChunk 131 40 40 18 171 2 20 cML_z33 rIL_z33 437 40 51 3171191 88197696 = (3422886, 111193132) := by decide +kernel
private theorem hPK_z33_4 : pluckerChunk 131 40 40 18 171 2 20 cML_z33 rIL_z33 437 40 11 3422886 111193132 = (3423702, 111293674) := by decide +kernel
private theorem hPK_z33_5 : pluckerChunk 131 40 40 18 171 2 20 cML_z33 rIL_z33 437 11 0 3423702 111293674 = (3423702, 111293674) := by decide +kernel
private theorem hPK_z33 : pluckerUGFast 131 40 40 18 171 2 = (3423702, 111293674) := by
  apply pluckerUGFast_of_chunk hMF_z33 hsB_z33 hML_z33 hRL_z33
  rw [show 40 + 171 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_z33_0]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_z33_1]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_z33_2]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z33_3]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z33_4]
  exact hPK_z33_5
private def cML_v33 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 284, 301, 317, 332, 346, 359, 371, 382, 392, 401, 409, 416, 422, 427, 431, 434, 436]
private def rIL_v33 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432]
private theorem hMF_v33 : cFastB 40 40 18 171 40 40 = 437 := by decide +kernel
private theorem hsB_v33 : Nat.sqrt 437 = 20 := by decide +kernel
private theorem hML_v33 : buildCMid 40 40 18 171 (nmin (131 + 1) 40) 0 = cML_v33 := by decide +kernel
private theorem hRL_v33 : buildRInf 40 437 200 1 = rIL_v33 := by decide +kernel
private theorem hTS_v33 : triStatsFast 131 40 40 18 = (48944, 3679103, 1259358) := by decide +kernel
private theorem hTR_v33_0 : triRankChunk 96 40 40 18 80 52 0 = 512675 := by decide +kernel
private theorem hTR_v33_1 : triRankChunk 96 40 40 18 52 0 512675 = 1374876 := by decide +kernel
private theorem hTR_v33 : triRankFastB 96 131 40 40 18 = 1374876 := by
  apply triRankFastB_of_chunk
  rw [show 131 + 1 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_v33_0]
  exact hTR_v33_1
private theorem hPK_v33_0 : pluckerChunk 131 40 40 18 171 40 20 cML_v33 rIL_v33 437 40 171 0 0 = (436866, 19251729) := by decide +kernel
private theorem hPK_v33_1 : pluckerChunk 131 40 40 18 171 40 20 cML_v33 rIL_v33 437 40 131 436866 19251729 = (1260008, 70707497) := by decide +kernel
private theorem hPK_v33_2 : pluckerChunk 131 40 40 18 171 40 20 cML_v33 rIL_v33 437 40 91 1260008 70707497 = (1427324, 86784061) := by decide +kernel
private theorem hPK_v33_3 : pluckerChunk 131 40 40 18 171 40 20 cML_v33 rIL_v33 437 40 51 1427324 86784061 = (1427324, 86784061) := by decide +kernel
private theorem hPK_v33_4 : pluckerChunk 131 40 40 18 171 40 20 cML_v33 rIL_v33 437 40 11 1427324 86784061 = (1427324, 86784061) := by decide +kernel
private theorem hPK_v33_5 : pluckerChunk 131 40 40 18 171 40 20 cML_v33 rIL_v33 437 11 0 1427324 86784061 = (1427324, 86784061) := by decide +kernel
private theorem hPK_v33 : pluckerUGFast 131 40 40 18 171 40 = (1427324, 86784061) := by
  apply pluckerUGFast_of_chunk hMF_v33 hsB_v33 hML_v33 hRL_v33
  rw [show 40 + 171 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_v33_0]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_v33_1]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_v33_2]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v33_3]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v33_4]
  exact hPK_v33_5

theorem entry33_2901 : proved 2901 3322 sheet33 := by
  change skewCheck 2901 3322 374 2 ⟨96, 131, 40, 40, 18, 40, 211⟩ = true
  exact skewCheck_of_vals hTS_v33 hTR_v33 hPK_z33 hPK_v33 (by decide +kernel)

def sheet49 : Device := ⟨⟨82, 112, 33, 33, 14, 33, 326⟩, 249, 1⟩

private def cML_z49 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 209, 222, 234, 245, 255, 264, 272, 279, 285, 290, 294, 297, 299]
private def rIL_z49 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286]
private theorem hMF_z49 : cFastB 33 33 14 145 33 33 = 300 := by decide +kernel
private theorem hsB_z49 : Nat.sqrt 300 = 17 := by decide +kernel
private theorem hML_z49 : buildCMid 33 33 14 145 (nmin (112 + 1) 33) 0 = cML_z49 := by decide +kernel
private theorem hRL_z49 : buildRInf 1 300 200 1 = rIL_z49 := by decide +kernel
private theorem hPK_z49_0 : pluckerChunk 112 33 33 14 145 1 17 cML_z49 rIL_z49 300 40 138 0 0 = (517701, 2795102) := by decide +kernel
private theorem hPK_z49_1 : pluckerChunk 112 33 33 14 145 1 17 cML_z49 rIL_z49 300 40 98 517701 2795102 = (1367851, 23173101) := by decide +kernel
private theorem hPK_z49_2 : pluckerChunk 112 33 33 14 145 1 17 cML_z49 rIL_z49 300 40 58 1367851 23173101 = (1745295, 46068665) := by decide +kernel
private theorem hPK_z49_3 : pluckerChunk 112 33 33 14 145 1 17 cML_z49 rIL_z49 300 40 18 1745295 46068665 = (1774104, 48682007) := by decide +kernel
private theorem hPK_z49_4 : pluckerChunk 112 33 33 14 145 1 17 cML_z49 rIL_z49 300 18 0 1774104 48682007 = (1774104, 48682007) := by decide +kernel
private theorem hPK_z49 : pluckerUGFast 112 33 33 14 145 1 = (1774104, 48682007) := by
  apply pluckerUGFast_of_chunk hMF_z49 hsB_z49 hML_z49 hRL_z49
  rw [show 33 + 145 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_z49_0]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_z49_1]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_z49_2]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_z49_3]
  exact hPK_z49_4
private def cML_v49 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 209, 222, 234, 245, 255, 264, 272, 279, 285, 290, 294, 297, 299]
private def rIL_v49 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem hMF_v49 : cFastB 33 33 14 145 33 33 = 300 := by decide +kernel
private theorem hsB_v49 : Nat.sqrt 300 = 17 := by decide +kernel
private theorem hML_v49 : buildCMid 33 33 14 145 (nmin (112 + 1) 33) 0 = cML_v49 := by decide +kernel
private theorem hRL_v49 : buildRInf 33 300 200 1 = rIL_v49 := by decide +kernel
private theorem hTS_v49 : triStatsFast 112 33 33 14 = (28950, 1852250, 610710) := by decide +kernel
private theorem hTR_v49_0 : triRankChunk 82 33 33 14 80 33 0 = 405646 := by decide +kernel
private theorem hTR_v49_1 : triRankChunk 82 33 33 14 33 0 405646 = 699296 := by decide +kernel
private theorem hTR_v49 : triRankFastB 82 112 33 33 14 = 699296 := by
  apply triRankFastB_of_chunk
  rw [show 112 + 1 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_v49_0]
  exact hTR_v49_1
private theorem hPK_v49_0 : pluckerChunk 112 33 33 14 145 33 17 cML_v49 rIL_v49 300 40 138 0 0 = (337763, 12832597) := by decide +kernel
private theorem hPK_v49_1 : pluckerChunk 112 33 33 14 145 33 17 cML_v49 rIL_v49 300 40 98 337763 12832597 = (725563, 36300576) := by decide +kernel
private theorem hPK_v49_2 : pluckerChunk 112 33 33 14 145 33 17 cML_v49 rIL_v49 300 40 58 725563 36300576 = (751618, 38676891) := by decide +kernel
private theorem hPK_v49_3 : pluckerChunk 112 33 33 14 145 33 17 cML_v49 rIL_v49 300 40 18 751618 38676891 = (751618, 38676891) := by decide +kernel
private theorem hPK_v49_4 : pluckerChunk 112 33 33 14 145 33 17 cML_v49 rIL_v49 300 18 0 751618 38676891 = (751618, 38676891) := by decide +kernel
private theorem hPK_v49 : pluckerUGFast 112 33 33 14 145 33 = (751618, 38676891) := by
  apply pluckerUGFast_of_chunk hMF_v49 hsB_v49 hML_v49 hRL_v49
  rw [show 33 + 145 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_v49_0]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_v49_1]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_v49_2]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_v49_3]
  exact hPK_v49_4

theorem entry49_2901 : proved 2901 3322 sheet49 := by
  change skewCheck 2901 3322 249 1 ⟨82, 112, 33, 33, 14, 33, 326⟩ = true
  exact skewCheck_of_vals hTS_v49 hTR_v49 hPK_z49 hPK_v49 (by decide +kernel)


theorem entry49_3001 : proved 3001 3322 sheet49 := by
  change skewCheck 3001 3322 249 1 ⟨82, 112, 33, 33, 14, 33, 326⟩ = true
  exact skewCheck_of_vals hTS_v49 hTR_v49 hPK_z49 hPK_v49 (by decide +kernel)

def sheet65 : Device := ⟨⟨64, 88, 26, 26, 10, 5, 84⟩, 25000, 8⟩

private def cML_z65 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_z65 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181]
private theorem hMF_z65 : cFastB 26 26 10 114 26 26 = 187 := by decide +kernel
private theorem hsB_z65 : Nat.sqrt 187 = 13 := by decide +kernel
private theorem hML_z65 : buildCMid 26 26 10 114 (nmin (88 + 1) 26) 0 = cML_z65 := by decide +kernel
private theorem hRL_z65 : buildRInf 8 187 200 1 = rIL_z65 := by decide +kernel
private theorem hPK_z65_0 : pluckerChunk 88 26 26 10 114 8 13 cML_z65 rIL_z65 187 40 100 0 0 = (269688, 4014514) := by decide +kernel
private theorem hPK_z65_1 : pluckerChunk 88 26 26 10 114 8 13 cML_z65 rIL_z65 187 40 60 269688 4014514 = (501348, 13510173) := by decide +kernel
private theorem hPK_z65_2 : pluckerChunk 88 26 26 10 114 8 13 cML_z65 rIL_z65 187 40 20 501348 13510173 = (514212, 14421108) := by decide +kernel
private theorem hPK_z65_3 : pluckerChunk 88 26 26 10 114 8 13 cML_z65 rIL_z65 187 20 0 514212 14421108 = (514212, 14421108) := by decide +kernel
private theorem hPK_z65 : pluckerUGFast 88 26 26 10 114 8 = (514212, 14421108) := by
  apply pluckerUGFast_of_chunk hMF_z65 hsB_z65 hML_z65 hRL_z65
  rw [show 26 + 114 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_z65_0]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_z65_1]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_z65_2]
  exact hPK_z65_3
private def cML_v65 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_v65 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180]
private theorem hMF_v65 : cFastB 26 26 10 114 26 26 = 187 := by decide +kernel
private theorem hsB_v65 : Nat.sqrt 187 = 13 := by decide +kernel
private theorem hML_v65 : buildCMid 26 26 10 114 (nmin (88 + 1) 26) 0 = cML_v65 := by decide +kernel
private theorem hRL_v65 : buildRInf 5 187 200 1 = rIL_v65 := by decide +kernel
private theorem hTS_v65 : triStatsFast 88 26 26 10 = (14212, 714527, 232738) := by decide +kernel
private theorem hTR_v65_0 : triRankChunk 64 26 26 10 80 9 0 = 256816 := by decide +kernel
private theorem hTR_v65_1 : triRankChunk 64 26 26 10 9 0 256816 = 266386 := by decide +kernel
private theorem hTR_v65 : triRankFastB 64 88 26 26 10 = 266386 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_v65_0]
  exact hTR_v65_1
private theorem hPK_v65_0 : pluckerChunk 88 26 26 10 114 5 13 cML_v65 rIL_v65 187 40 100 0 0 = (284477, 3283319) := by decide +kernel
private theorem hPK_v65_1 : pluckerChunk 88 26 26 10 114 5 13 cML_v65 rIL_v65 187 40 60 284477 3283319 = (546377, 13057659) := by decide +kernel
private theorem hPK_v65_2 : pluckerChunk 88 26 26 10 114 5 13 cML_v65 rIL_v65 187 40 20 546377 13057659 = (569668, 14630275) := by decide +kernel
private theorem hPK_v65_3 : pluckerChunk 88 26 26 10 114 5 13 cML_v65 rIL_v65 187 20 0 569668 14630275 = (569668, 14630275) := by decide +kernel
private theorem hPK_v65 : pluckerUGFast 88 26 26 10 114 5 = (569668, 14630275) := by
  apply pluckerUGFast_of_chunk hMF_v65 hsB_v65 hML_v65 hRL_v65
  rw [show 26 + 114 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_v65_0]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_v65_1]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_v65_2]
  exact hPK_v65_3

theorem entry65_3201 : proved 3201 3322 sheet65 := by
  change skewCheck 3201 3322 25000 8 ⟨64, 88, 26, 26, 10, 5, 84⟩ = true
  exact skewCheck_of_vals hTS_v65 hTR_v65 hPK_z65 hPK_v65 (by decide +kernel)

def sheet81 : Device := ⟨⟨51, 70, 20, 20, 7, 3, 117⟩, 25000, 6⟩

private def cML_z81 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_z81 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106]
private theorem hMF_z81 : cFastB 20 20 7 90 20 20 = 112 := by decide +kernel
private theorem hsB_z81 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem hML_z81 : buildCMid 20 20 7 90 (nmin (70 + 1) 20) 0 = cML_z81 := by decide +kernel
private theorem hRL_z81 : buildRInf 6 112 200 1 = rIL_z81 := by decide +kernel
private theorem hPK_z81_0 : pluckerChunk 70 20 20 7 90 6 10 cML_z81 rIL_z81 112 40 70 0 0 = (140236, 2082820) := by decide +kernel
private theorem hPK_z81_1 : pluckerChunk 70 20 20 7 90 6 10 cML_z81 rIL_z81 112 40 30 140236 2082820 = (199967, 4464415) := by decide +kernel
private theorem hPK_z81_2 : pluckerChunk 70 20 20 7 90 6 10 cML_z81 rIL_z81 112 30 0 199967 4464415 = (199967, 4464415) := by decide +kernel
private theorem hPK_z81 : pluckerUGFast 70 20 20 7 90 6 = (199967, 4464415) := by
  apply pluckerUGFast_of_chunk hMF_z81 hsB_z81 hML_z81 hRL_z81
  rw [show 20 + 90 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_z81_0]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_z81_1]
  exact hPK_z81_2
private def cML_v81 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_v81 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103]
private theorem hMF_v81 : cFastB 20 20 7 90 20 20 = 112 := by decide +kernel
private theorem hsB_v81 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem hML_v81 : buildCMid 20 20 7 90 (nmin (70 + 1) 20) 0 = cML_v81 := by decide +kernel
private theorem hRL_v81 : buildRInf 3 112 200 1 = rIL_v81 := by decide +kernel
private theorem hTS_v81 : triStatsFast 70 20 20 7 = (6832, 272076, 84700) := by decide +kernel
private theorem hTR_v81_0 : triRankChunk 51 20 20 7 71 0 0 = 103292 := by decide +kernel
private theorem hTR_v81 : triRankFastB 51 70 20 20 7 = 103292 := by
  apply triRankFastB_of_chunk
  exact hTR_v81_0
private theorem hPK_v81_0 : pluckerChunk 70 20 20 7 90 3 10 cML_v81 rIL_v81 112 40 70 0 0 = (151566, 1715730) := by decide +kernel
private theorem hPK_v81_1 : pluckerChunk 70 20 20 7 90 3 10 cML_v81 rIL_v81 112 40 30 151566 1715730 = (227981, 4537222) := by decide +kernel
private theorem hPK_v81_2 : pluckerChunk 70 20 20 7 90 3 10 cML_v81 rIL_v81 112 30 0 227981 4537222 = (228019, 4539779) := by decide +kernel
private theorem hPK_v81 : pluckerUGFast 70 20 20 7 90 3 = (228019, 4539779) := by
  apply pluckerUGFast_of_chunk hMF_v81 hsB_v81 hML_v81 hRL_v81
  rw [show 20 + 90 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_v81_0]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_v81_1]
  exact hPK_v81_2

theorem entry81_3001 : proved 3001 3322 sheet81 := by
  change skewCheck 3001 3322 25000 6 ⟨51, 70, 20, 20, 7, 3, 117⟩ = true
  exact skewCheck_of_vals hTS_v81 hTR_v81 hPK_z81 hPK_v81 (by decide +kernel)

def sheet97 : Device := ⟨⟨45, 62, 17, 17, 6, 1, 134⟩, 8500000, 6⟩

private def cML_z97 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_z97 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81]
private theorem hMF_z97 : cFastB 17 17 6 79 17 17 = 84 := by decide +kernel
private theorem hsB_z97 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem hML_z97 : buildCMid 17 17 6 79 (nmin (62 + 1) 17) 0 = cML_z97 := by decide +kernel
private theorem hRL_z97 : buildRInf 6 84 200 1 = rIL_z97 := by decide +kernel
private theorem hPK_z97_0 : pluckerChunk 62 17 17 6 79 6 9 cML_z97 rIL_z97 84 40 56 0 0 = (92382, 1458045) := by decide +kernel
private theorem hPK_z97_1 : pluckerChunk 62 17 17 6 79 6 9 cML_z97 rIL_z97 84 40 16 92382 1458045 = (115287, 2364827) := by decide +kernel
private theorem hPK_z97_2 : pluckerChunk 62 17 17 6 79 6 9 cML_z97 rIL_z97 84 16 0 115287 2364827 = (115287, 2364827) := by decide +kernel
private theorem hPK_z97 : pluckerUGFast 62 17 17 6 79 6 = (115287, 2364827) := by
  apply pluckerUGFast_of_chunk hMF_z97 hsB_z97 hML_z97 hRL_z97
  rw [show 17 + 79 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_z97_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_z97_1]
  exact hPK_z97_2
private def cML_v97 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_v97 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem hMF_v97 : cFastB 17 17 6 79 17 17 = 84 := by decide +kernel
private theorem hsB_v97 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem hML_v97 : buildCMid 17 17 6 79 (nmin (62 + 1) 17) 0 = cML_v97 := by decide +kernel
private theorem hRL_v97 : buildRInf 1 84 200 1 = rIL_v97 := by decide +kernel
private theorem hTS_v97 : triStatsFast 62 17 17 6 = (4578, 160706, 48258) := by decide +kernel
private theorem hTR_v97_0 : triRankChunk 45 17 17 6 63 0 0 = 61306 := by decide +kernel
private theorem hTR_v97 : triRankFastB 45 62 17 17 6 = 61306 := by
  apply triRankFastB_of_chunk
  exact hTR_v97_0
private theorem hPK_v97_0 : pluckerChunk 62 17 17 6 79 1 9 cML_v97 rIL_v97 84 40 56 0 0 = (108703, 1046240) := by decide +kernel
private theorem hPK_v97_1 : pluckerChunk 62 17 17 6 79 1 9 cML_v97 rIL_v97 84 40 16 108703 1046240 = (149274, 2437113) := by decide +kernel
private theorem hPK_v97_2 : pluckerChunk 62 17 17 6 79 1 9 cML_v97 rIL_v97 84 16 0 149274 2437113 = (149274, 2437113) := by decide +kernel
private theorem hPK_v97 : pluckerUGFast 62 17 17 6 79 1 = (149274, 2437113) := by
  apply pluckerUGFast_of_chunk hMF_v97 hsB_v97 hML_v97 hRL_v97
  rw [show 17 + 79 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_v97_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_v97_1]
  exact hPK_v97_2

theorem entry97_2901 : proved 2901 3322 sheet97 := by
  change skewCheck 2901 3322 8500000 6 ⟨45, 62, 17, 17, 6, 1, 134⟩ = true
  exact skewCheck_of_vals hTS_v97 hTR_v97 hPK_z97 hPK_v97 (by decide +kernel)

def sheet113 : Device := ⟨⟨34, 47, 13, 13, 5, 1, 103⟩, 99, 0⟩

private def cML_z113 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_z113 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_z113 : cFastB 13 13 5 60 13 13 = 54 := by decide +kernel
private theorem hsB_z113 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_z113 : buildCMid 13 13 5 60 (nmin (47 + 1) 13) 0 = cML_z113 := by decide +kernel
private theorem hRL_z113 : buildRInf 0 54 200 1 = rIL_z113 := by decide +kernel
private theorem hPK_z113_0 : pluckerChunk 47 13 13 5 60 0 7 cML_z113 rIL_z113 54 40 33 0 0 = (52564, 475187) := by decide +kernel
private theorem hPK_z113_1 : pluckerChunk 47 13 13 5 60 0 7 cML_z113 rIL_z113 54 33 0 52564 475187 = (59648, 696734) := by decide +kernel
private theorem hPK_z113 : pluckerUGFast 47 13 13 5 60 0 = (59648, 696734) := by
  apply pluckerUGFast_of_chunk hMF_z113 hsB_z113 hML_z113 hRL_z113
  rw [show 13 + 60 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_z113_0]
  exact hPK_z113_1
private def cML_v113 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_v113 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem hMF_v113 : cFastB 13 13 5 60 13 13 = 54 := by decide +kernel
private theorem hsB_v113 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_v113 : buildCMid 13 13 5 60 (nmin (47 + 1) 13) 0 = cML_v113 := by decide +kernel
private theorem hRL_v113 : buildRInf 1 54 200 1 = rIL_v113 := by decide +kernel
private theorem hTS_v113 : triStatsFast 47 13 13 5 = (2241, 59688, 18199) := by decide +kernel
private theorem hTR_v113_0 : triRankChunk 34 13 13 5 48 0 0 = 22665 := by decide +kernel
private theorem hTR_v113 : triRankFastB 34 47 13 13 5 = 22665 := by
  apply triRankFastB_of_chunk
  exact hTR_v113_0
private theorem hPK_v113_0 : pluckerChunk 47 13 13 5 60 1 7 cML_v113 rIL_v113 54 40 33 0 0 = (49296, 522131) := by decide +kernel
private theorem hPK_v113_1 : pluckerChunk 47 13 13 5 60 1 7 cML_v113 rIL_v113 54 33 0 49296 522131 = (54489, 693045) := by decide +kernel
private theorem hPK_v113 : pluckerUGFast 47 13 13 5 60 1 = (54489, 693045) := by
  apply pluckerUGFast_of_chunk hMF_v113 hsB_v113 hML_v113 hRL_v113
  rw [show 13 + 60 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_v113_0]
  exact hPK_v113_1

theorem entry113_3001 : proved 3001 3322 sheet113 := by
  change skewCheck 3001 3322 99 0 ⟨34, 47, 13, 13, 5, 1, 103⟩ = true
  exact skewCheck_of_vals hTS_v113 hTR_v113 hPK_z113 hPK_v113 (by decide +kernel)


end Koala7039.Projection.Cases
