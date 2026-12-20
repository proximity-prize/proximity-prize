import ProximityPrize.SubmissionLower.W141ProjectionRank7045PartBundle000
import ProximityPrize.SubmissionLower.ProjectionRule7039

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem endProjug155 : pluckerUGFast 62 17 17 6 79 1 = (149274, 2437113) := w141ug119

private def cML_endProjug156 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_endProjug156 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81]
private theorem cMF_endProjug156 : cFastB 17 17 6 79 17 17 = 84 := by decide +kernel
private theorem root_endProjug156 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_endProjug156 : buildCMid 17 17 6 79 (nmin (62 + 1) 17) 0 = cML_endProjug156 := by decide +kernel
private theorem rl_endProjug156 : buildRInf 6 84 200 1 = rIL_endProjug156 := by decide +kernel
private theorem endProjug156_0 : pluckerChunk 62 17 17 6 79 6 9 cML_endProjug156 rIL_endProjug156 84 26 70 0 0 = (56864, 609155) := by decide +kernel
private theorem endProjug156_1 : pluckerChunk 62 17 17 6 79 6 9 cML_endProjug156 rIL_endProjug156 84 26 44 56864 609155 = (109722, 2097057) := by decide +kernel
private theorem endProjug156_2 : pluckerChunk 62 17 17 6 79 6 9 cML_endProjug156 rIL_endProjug156 84 26 18 109722 2097057 = (115287, 2364827) := by decide +kernel
private theorem endProjug156_3 : pluckerChunk 62 17 17 6 79 6 9 cML_endProjug156 rIL_endProjug156 84 18 0 115287 2364827 = (115287, 2364827) := by decide +kernel
theorem endProjug156 : pluckerUGFast 62 17 17 6 79 6 = (115287, 2364827) := by
  apply pluckerUGFast_of_chunk cMF_endProjug156 root_endProjug156 cm_endProjug156 rl_endProjug156
  rw [show 17 + 79 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, endProjug156_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, endProjug156_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, endProjug156_2]
  exact endProjug156_3

private def cML_endProjug157 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_endProjug157 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177]
private theorem cMF_endProjug157 : cFastB 26 26 9 118 26 26 = 180 := by decide +kernel
private theorem root_endProjug157 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_endProjug157 : buildCMid 26 26 9 118 (nmin (92 + 1) 26) 0 = cML_endProjug157 := by decide +kernel
private theorem rl_endProjug157 : buildRInf 6 180 200 1 = rIL_endProjug157 := by decide +kernel
private theorem endProjug157_0 : pluckerChunk 92 26 26 9 118 6 13 cML_endProjug157 rIL_endProjug157 180 26 118 0 0 = (126810, 1135940) := by decide +kernel
private theorem endProjug157_1 : pluckerChunk 92 26 26 9 118 6 13 cML_endProjug157 rIL_endProjug157 180 26 92 126810 1135940 = (398979, 6867895) := by decide +kernel
private theorem endProjug157_2 : pluckerChunk 92 26 26 9 118 6 13 cML_endProjug157 rIL_endProjug157 180 26 66 398979 6867895 = (550091, 13849077) := by decide +kernel
private theorem endProjug157_3 : pluckerChunk 92 26 26 9 118 6 13 cML_endProjug157 rIL_endProjug157 180 26 40 550091 13849077 = (585369, 16265664) := by decide +kernel
private theorem endProjug157_4 : pluckerChunk 92 26 26 9 118 6 13 cML_endProjug157 rIL_endProjug157 180 26 14 585369 16265664 = (585369, 16265664) := by decide +kernel
private theorem endProjug157_5 : pluckerChunk 92 26 26 9 118 6 13 cML_endProjug157 rIL_endProjug157 180 14 0 585369 16265664 = (585369, 16265664) := by decide +kernel
theorem endProjug157 : pluckerUGFast 92 26 26 9 118 6 = (585369, 16265664) := by
  apply pluckerUGFast_of_chunk cMF_endProjug157 root_endProjug157 cm_endProjug157 rl_endProjug157
  rw [show 26 + 118 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, endProjug157_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, endProjug157_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, endProjug157_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, endProjug157_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, endProjug157_4]
  exact endProjug157_5

private def cML_endProjug158 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_endProjug158 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_endProjug158 : cFastB 18 18 6 84 18 18 = 91 := by decide +kernel
private theorem root_endProjug158 : Nat.sqrt 91 = 9 := by decide +kernel
private theorem cm_endProjug158 : buildCMid 18 18 6 84 (nmin (66 + 1) 18) 0 = cML_endProjug158 := by decide +kernel
private theorem rl_endProjug158 : buildRInf 1 91 200 1 = rIL_endProjug158 := by decide +kernel
private theorem endProjug158_0 : pluckerChunk 66 18 18 6 84 1 9 cML_endProjug158 rIL_endProjug158 91 26 76 0 0 = (72262, 350078) := by decide +kernel
private theorem endProjug158_1 : pluckerChunk 66 18 18 6 84 1 9 cML_endProjug158 rIL_endProjug158 91 26 50 72262 350078 = (158067, 2084233) := by decide +kernel
private theorem endProjug158_2 : pluckerChunk 66 18 18 6 84 1 9 cML_endProjug158 rIL_endProjug158 91 26 24 158067 2084233 = (183512, 3176143) := by decide +kernel
private theorem endProjug158_3 : pluckerChunk 66 18 18 6 84 1 9 cML_endProjug158 rIL_endProjug158 91 24 0 183512 3176143 = (183572, 3179914) := by decide +kernel
theorem endProjug158 : pluckerUGFast 66 18 18 6 84 1 = (183572, 3179914) := by
  apply pluckerUGFast_of_chunk cMF_endProjug158 root_endProjug158 cm_endProjug158 rl_endProjug158
  rw [show 18 + 84 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, endProjug158_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, endProjug158_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, endProjug158_2]
  exact endProjug158_3

theorem endProjstats080 : triStatsFast 94 30 30 13 = (20160, 1093281, 386162) := w141stats026

theorem endProjrank080 : triRankFastB 69 94 30 30 13 = 406399 := w141rank026

private def cML_endProjug159 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_endProjug159 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240]
private theorem cMF_endProjug159 : cFastB 30 30 13 124 30 30 = 252 := by decide +kernel
private theorem root_endProjug159 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_endProjug159 : buildCMid 30 30 13 124 (nmin (94 + 1) 30) 0 = cML_endProjug159 := by decide +kernel
private theorem rl_endProjug159 : buildRInf 7 252 200 1 = rIL_endProjug159 := by decide +kernel
private theorem endProjug159_0 : pluckerChunk 94 30 30 13 124 7 15 cML_endProjug159 rIL_endProjug159 252 26 128 0 0 = (131180, 1292220) := by decide +kernel
private theorem endProjug159_1 : pluckerChunk 94 30 30 13 124 7 15 cML_endProjug159 rIL_endProjug159 252 26 102 131180 1292220 = (520568, 8626225) := by decide +kernel
private theorem endProjug159_2 : pluckerChunk 94 30 30 13 124 7 15 cML_endProjug159 rIL_endProjug159 252 26 76 520568 8626225 = (752774, 18651747) := by decide +kernel
private theorem endProjug159_3 : pluckerChunk 94 30 30 13 124 7 15 cML_endProjug159 rIL_endProjug159 252 26 50 752774 18651747 = (819518, 23079048) := by decide +kernel
private theorem endProjug159_4 : pluckerChunk 94 30 30 13 124 7 15 cML_endProjug159 rIL_endProjug159 252 26 24 819518 23079048 = (819814, 23105195) := by decide +kernel
private theorem endProjug159_5 : pluckerChunk 94 30 30 13 124 7 15 cML_endProjug159 rIL_endProjug159 252 24 0 819814 23105195 = (819814, 23105195) := by decide +kernel
theorem endProjug159 : pluckerUGFast 94 30 30 13 124 7 = (819814, 23105195) := by
  apply pluckerUGFast_of_chunk cMF_endProjug159 root_endProjug159 cm_endProjug159 rl_endProjug159
  rw [show 30 + 124 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, endProjug159_0]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, endProjug159_1]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, endProjug159_2]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, endProjug159_3]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, endProjug159_4]
  exact endProjug159_5

theorem endProjug160 : pluckerUGFast 94 30 30 13 124 2 = (992458, 23604354) := w141ug050

theorem endProjstats081 : triStatsFast 71 21 21 9 = (7995, 324350, 106885) := w141stats035

theorem endProjrank081 : triRankFastB 52 71 21 21 9 = 123194 := w141rank035

private def cML_endProjug161 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_endProjug161 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126]
private theorem cMF_endProjug161 : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem root_endProjug161 : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_endProjug161 : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_endProjug161 := by decide +kernel
private theorem rl_endProjug161 : buildRInf 3 130 200 1 = rIL_endProjug161 := by decide +kernel
private theorem endProjug161_0 : pluckerChunk 71 21 21 9 92 3 11 cML_endProjug161 rIL_endProjug161 130 26 87 0 0 = (90954, 571890) := by decide +kernel
private theorem endProjug161_1 : pluckerChunk 71 21 21 9 92 3 11 cML_endProjug161 rIL_endProjug161 130 26 61 90954 571890 = (224877, 3321207) := by decide +kernel
private theorem endProjug161_2 : pluckerChunk 71 21 21 9 92 3 11 cML_endProjug161 rIL_endProjug161 130 26 35 224877 3321207 = (271686, 5379292) := by decide +kernel
private theorem endProjug161_3 : pluckerChunk 71 21 21 9 92 3 11 cML_endProjug161 rIL_endProjug161 130 26 9 271686 5379292 = (272424, 5426245) := by decide +kernel
private theorem endProjug161_4 : pluckerChunk 71 21 21 9 92 3 11 cML_endProjug161 rIL_endProjug161 130 9 0 272424 5426245 = (272424, 5426245) := by decide +kernel
theorem endProjug161 : pluckerUGFast 71 21 21 9 92 3 = (272424, 5426245) := by
  apply pluckerUGFast_of_chunk cMF_endProjug161 root_endProjug161 cm_endProjug161 rl_endProjug161
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, endProjug161_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, endProjug161_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, endProjug161_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, endProjug161_3]
  exact endProjug161_4

theorem endProjug162 : pluckerUGFast 71 21 21 9 92 1 = (304105, 5475618) := w141ug067

private def cML_endProjug163 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_endProjug163 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_endProjug163 : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_endProjug163 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_endProjug163 : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_endProjug163 := by decide +kernel
private theorem rl_endProjug163 : buildRInf 1 70 200 1 = rIL_endProjug163 := by decide +kernel
private theorem endProjug163_0 : pluckerChunk 52 15 15 6 67 1 8 cML_endProjug163 rIL_endProjug163 70 26 56 0 0 = (46278, 253471) := by decide +kernel
private theorem endProjug163_1 : pluckerChunk 52 15 15 6 67 1 8 cML_endProjug163 rIL_endProjug163 70 26 30 46278 253471 = (84133, 1085146) := by decide +kernel
private theorem endProjug163_2 : pluckerChunk 52 15 15 6 67 1 8 cML_endProjug163 rIL_endProjug163 70 26 4 84133 1085146 = (86716, 1191345) := by decide +kernel
private theorem endProjug163_3 : pluckerChunk 52 15 15 6 67 1 8 cML_endProjug163 rIL_endProjug163 70 4 0 86716 1191345 = (86716, 1191345) := by decide +kernel
theorem endProjug163 : pluckerUGFast 52 15 15 6 67 1 = (86716, 1191345) := by
  apply pluckerUGFast_of_chunk cMF_endProjug163 root_endProjug163 cm_endProjug163 rl_endProjug163
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, endProjug163_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, endProjug163_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, endProjug163_2]
  exact endProjug163_3


end Koala7039.Projection

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem endProjstats082 : triStatsFast 83 26 26 11 = (13632, 651152, 225518) := w141stats050

theorem endProjrank082 : triRankFastB 61 83 26 26 11 = 244562 := w141rank050

private def cML_endProjug164 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_endProjug164 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177]
private theorem cMF_endProjug164 : cFastB 26 26 11 109 26 26 = 192 := by decide +kernel
private theorem root_endProjug164 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_endProjug164 : buildCMid 26 26 11 109 (nmin (83 + 1) 26) 0 = cML_endProjug164 := by decide +kernel
private theorem rl_endProjug164 : buildRInf 10 192 200 1 = rIL_endProjug164 := by decide +kernel
private theorem endProjug164_0 : pluckerChunk 83 26 26 11 109 10 13 cML_endProjug164 rIL_endProjug164 192 26 109 0 0 = (106779, 1374220) := by decide +kernel
private theorem endProjug164_1 : pluckerChunk 83 26 26 11 109 10 13 cML_endProjug164 rIL_endProjug164 192 26 83 106779 1374220 = (330520, 6994879) := by decide +kernel
private theorem endProjug164_2 : pluckerChunk 83 26 26 11 109 10 13 cML_endProjug164 rIL_endProjug164 192 26 57 330520 6994879 = (424549, 11662784) := by decide +kernel
private theorem endProjug164_3 : pluckerChunk 83 26 26 11 109 10 13 cML_endProjug164 rIL_endProjug164 192 26 31 424549 11662784 = (429264, 11993508) := by decide +kernel
private theorem endProjug164_4 : pluckerChunk 83 26 26 11 109 10 13 cML_endProjug164 rIL_endProjug164 192 26 5 429264 11993508 = (429264, 11993508) := by decide +kernel
private theorem endProjug164_5 : pluckerChunk 83 26 26 11 109 10 13 cML_endProjug164 rIL_endProjug164 192 5 0 429264 11993508 = (429264, 11993508) := by decide +kernel
theorem endProjug164 : pluckerUGFast 83 26 26 11 109 10 = (429264, 11993508) := by
  apply pluckerUGFast_of_chunk cMF_endProjug164 root_endProjug164 cm_endProjug164 rl_endProjug164
  rw [show 26 + 109 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, endProjug164_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, endProjug164_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, endProjug164_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, endProjug164_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, endProjug164_4]
  exact endProjug164_5

theorem endProjug165 : pluckerUGFast 83 26 26 11 109 0 = (650945, 12594044) := w141ug101

private def cML_endProjug166 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_endProjug166 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132]
private theorem cMF_endProjug166 : cFastB 22 22 9 93 22 22 = 140 := by decide +kernel
private theorem root_endProjug166 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_endProjug166 : buildCMid 22 22 9 93 (nmin (71 + 1) 22) 0 = cML_endProjug166 := by decide +kernel
private theorem rl_endProjug166 : buildRInf 8 140 200 1 = rIL_endProjug166 := by decide +kernel
private theorem endProjug166_0 : pluckerChunk 71 22 22 9 93 8 11 cML_endProjug166 rIL_endProjug166 140 26 89 0 0 = (84725, 956090) := by decide +kernel
private theorem endProjug166_1 : pluckerChunk 71 22 22 9 93 8 11 cML_endProjug166 rIL_endProjug166 140 26 63 84725 956090 = (205936, 4131479) := by decide +kernel
private theorem endProjug166_2 : pluckerChunk 71 22 22 9 93 8 11 cML_endProjug166 rIL_endProjug166 140 26 37 205936 4131479 = (235602, 5567824) := by decide +kernel
private theorem endProjug166_3 : pluckerChunk 71 22 22 9 93 8 11 cML_endProjug166 rIL_endProjug166 140 26 11 235602 5567824 = (235602, 5567824) := by decide +kernel
private theorem endProjug166_4 : pluckerChunk 71 22 22 9 93 8 11 cML_endProjug166 rIL_endProjug166 140 11 0 235602 5567824 = (235602, 5567824) := by decide +kernel
theorem endProjug166 : pluckerUGFast 71 22 22 9 93 8 = (235602, 5567824) := by
  apply pluckerUGFast_of_chunk cMF_endProjug166 root_endProjug166 cm_endProjug166 rl_endProjug166
  rw [show 22 + 93 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, endProjug166_0]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, endProjug166_1]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, endProjug166_2]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, endProjug166_3]
  exact endProjug166_4

private def cML_endProjug167 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_endProjug167 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132]
private theorem cMF_endProjug167 : cFastB 22 22 9 93 22 22 = 140 := by decide +kernel
private theorem root_endProjug167 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_endProjug167 : buildCMid 22 22 9 93 (nmin (71 + 1) 22) 0 = cML_endProjug167 := by decide +kernel
private theorem rl_endProjug167 : buildRInf 0 140 200 1 = rIL_endProjug167 := by decide +kernel
private theorem endProjug167_0 : pluckerChunk 71 22 22 9 93 0 11 cML_endProjug167 rIL_endProjug167 140 26 89 0 0 = (98300, 295464) := by decide +kernel
private theorem endProjug167_1 : pluckerChunk 71 22 22 9 93 0 11 cML_endProjug167 rIL_endProjug167 140 26 63 98300 295464 = (266120, 2629241) := by decide +kernel
private theorem endProjug167_2 : pluckerChunk 71 22 22 9 93 0 11 cML_endProjug167 rIL_endProjug167 140 26 37 266120 2629241 = (341912, 5460013) := by decide +kernel
private theorem endProjug167_3 : pluckerChunk 71 22 22 9 93 0 11 cML_endProjug167 rIL_endProjug167 140 26 11 341912 5460013 = (348248, 5821264) := by decide +kernel
private theorem endProjug167_4 : pluckerChunk 71 22 22 9 93 0 11 cML_endProjug167 rIL_endProjug167 140 11 0 348248 5821264 = (348248, 5821264) := by decide +kernel
theorem endProjug167 : pluckerUGFast 71 22 22 9 93 0 = (348248, 5821264) := by
  apply pluckerUGFast_of_chunk cMF_endProjug167 root_endProjug167 cm_endProjug167 rl_endProjug167
  rw [show 22 + 93 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, endProjug167_0]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, endProjug167_1]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, endProjug167_2]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, endProjug167_3]
  exact endProjug167_4

theorem endProjstats083 : triStatsFast 59 17 17 6 = (4326, 145334, 45528) := w141stats060

theorem endProjrank083 : triRankFastB 43 59 17 17 6 = 55258 := w141rank060

private def cML_endProjug168 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_endProjug168 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80]
private theorem cMF_endProjug168 : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_endProjug168 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_endProjug168 : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_endProjug168 := by decide +kernel
private theorem rl_endProjug168 : buildRInf 4 84 200 1 = rIL_endProjug168 := by decide +kernel
private theorem endProjug168_0 : pluckerChunk 59 17 17 6 76 4 9 cML_endProjug168 rIL_endProjug168 84 26 67 0 0 = (55835, 476705) := by decide +kernel
private theorem endProjug168_1 : pluckerChunk 59 17 17 6 76 4 9 cML_endProjug168 rIL_endProjug168 84 26 41 55835 476705 = (107549, 1799455) := by decide +kernel
private theorem endProjug168_2 : pluckerChunk 59 17 17 6 76 4 9 cML_endProjug168 rIL_endProjug168 84 26 15 107549 1799455 = (112724, 2034622) := by decide +kernel
private theorem endProjug168_3 : pluckerChunk 59 17 17 6 76 4 9 cML_endProjug168 rIL_endProjug168 84 15 0 112724 2034622 = (112724, 2034622) := by decide +kernel
theorem endProjug168 : pluckerUGFast 59 17 17 6 76 4 = (112724, 2034622) := by
  apply pluckerUGFast_of_chunk cMF_endProjug168 root_endProjug168 cm_endProjug168 rl_endProjug168
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, endProjug168_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, endProjug168_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, endProjug168_2]
  exact endProjug168_3

theorem endProjug169 : pluckerUGFast 59 17 17 6 76 0 = (144994, 2080789) := w141ug121

theorem endProjstats084 : triStatsFast 44 12 12 5 = (1872, 46604, 14155) := by decide +kernel

private theorem endProjrank084_0 : triRankChunk 32 12 12 5 45 0 0 = 18003 := by decide +kernel
theorem endProjrank084 : triRankFastB 32 44 12 12 5 = 18003 := by
  apply triRankFastB_of_chunk
  exact endProjrank084_0

private def cML_endProjug170 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_endProjug170 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46]
private theorem cMF_endProjug170 : cFastB 12 12 5 56 12 12 = 48 := by decide +kernel
private theorem root_endProjug170 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem cm_endProjug170 : buildCMid 12 12 5 56 (nmin (44 + 1) 12) 0 = cML_endProjug170 := by decide +kernel
private theorem rl_endProjug170 : buildRInf 1 48 200 1 = rIL_endProjug170 := by decide +kernel
private theorem endProjug170_0 : pluckerChunk 44 12 12 5 56 1 6 cML_endProjug170 rIL_endProjug170 48 26 42 0 0 = (28349, 184709) := by decide +kernel
private theorem endProjug170_1 : pluckerChunk 44 12 12 5 56 1 6 cML_endProjug170 rIL_endProjug170 48 26 16 28349 184709 = (42361, 509634) := by decide +kernel
private theorem endProjug170_2 : pluckerChunk 44 12 12 5 56 1 6 cML_endProjug170 rIL_endProjug170 48 16 0 42361 509634 = (42374, 510185) := by decide +kernel
theorem endProjug170 : pluckerUGFast 44 12 12 5 56 1 = (42374, 510185) := by
  apply pluckerUGFast_of_chunk cMF_endProjug170 root_endProjug170 cm_endProjug170 rl_endProjug170
  rw [show 12 + 56 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, endProjug170_0]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, endProjug170_1]
  exact endProjug170_2


end Koala7039.Projection

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_endProjug171 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_endProjug171 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_endProjug171 : cFastB 12 12 5 56 12 12 = 48 := by decide +kernel
private theorem root_endProjug171 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem cm_endProjug171 : buildCMid 12 12 5 56 (nmin (44 + 1) 12) 0 = cML_endProjug171 := by decide +kernel
private theorem rl_endProjug171 : buildRInf 0 48 200 1 = rIL_endProjug171 := by decide +kernel
private theorem endProjug171_0 : pluckerChunk 44 12 12 5 56 0 6 cML_endProjug171 rIL_endProjug171 48 26 42 0 0 = (29793, 148931) := by decide +kernel
private theorem endProjug171_1 : pluckerChunk 44 12 12 5 56 0 6 cML_endProjug171 rIL_endProjug171 48 26 16 29793 148931 = (46485, 508195) := by decide +kernel
private theorem endProjug171_2 : pluckerChunk 44 12 12 5 56 0 6 cML_endProjug171 rIL_endProjug171 48 16 0 46485 508195 = (46604, 512957) := by decide +kernel
theorem endProjug171 : pluckerUGFast 44 12 12 5 56 0 = (46604, 512957) := by
  apply pluckerUGFast_of_chunk cMF_endProjug171 root_endProjug171 cm_endProjug171 rl_endProjug171
  rw [show 12 + 56 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, endProjug171_0]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, endProjug171_1]
  exact endProjug171_2

theorem endProjstats085 : triStatsFast 44 11 11 3 = (1422, 35052, 9274) := by decide +kernel

private theorem endProjrank085_0 : triRankChunk 32 11 11 3 45 0 0 = 13900 := by decide +kernel
theorem endProjrank085 : triRankFastB 32 44 11 11 3 = 13900 := by
  apply triRankFastB_of_chunk
  exact endProjrank085_0

private def cML_endProjug172 : List ℕ := [1, 3, 6, 10, 14, 18, 22, 26, 30, 33, 35]
private def rIL_endProjug172 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem cMF_endProjug172 : cFastB 11 11 3 55 11 11 = 36 := by decide +kernel
private theorem root_endProjug172 : Nat.sqrt 36 = 6 := by decide +kernel
private theorem cm_endProjug172 : buildCMid 11 11 3 55 (nmin (44 + 1) 11) 0 = cML_endProjug172 := by decide +kernel
private theorem rl_endProjug172 : buildRInf 0 36 200 1 = rIL_endProjug172 := by decide +kernel
private theorem endProjug172_0 : pluckerChunk 44 11 11 3 55 0 6 cML_endProjug172 rIL_endProjug172 36 26 40 0 0 = (23385, 133041) := by decide +kernel
private theorem endProjug172_1 : pluckerChunk 44 11 11 3 55 0 6 cML_endProjug172 rIL_endProjug172 36 26 14 23385 133041 = (34773, 394787) := by decide +kernel
private theorem endProjug172_2 : pluckerChunk 44 11 11 3 55 0 6 cML_endProjug172 rIL_endProjug172 36 14 0 34773 394787 = (34796, 395750) := by decide +kernel
theorem endProjug172 : pluckerUGFast 44 11 11 3 55 0 = (34796, 395750) := by
  apply pluckerUGFast_of_chunk cMF_endProjug172 root_endProjug172 cm_endProjug172 rl_endProjug172
  rw [show 11 + 55 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, endProjug172_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, endProjug172_1]
  exact endProjug172_2

private def cML_endProjug173 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_endProjug173 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63]
private theorem cMF_endProjug173 : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_endProjug173 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_endProjug173 : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_endProjug173 := by decide +kernel
private theorem rl_endProjug173 : buildRInf 3 70 200 1 = rIL_endProjug173 := by decide +kernel
private theorem endProjug173_0 : pluckerChunk 52 15 15 6 67 3 8 cML_endProjug173 rIL_endProjug173 70 26 56 0 0 = (43294, 345792) := by decide +kernel
private theorem endProjug173_1 : pluckerChunk 52 15 15 6 67 3 8 cML_endProjug173 rIL_endProjug173 70 26 30 43294 345792 = (74707, 1133648) := by decide +kernel
private theorem endProjug173_2 : pluckerChunk 52 15 15 6 67 3 8 cML_endProjug173 rIL_endProjug173 70 26 4 74707 1133648 = (75635, 1174578) := by decide +kernel
private theorem endProjug173_3 : pluckerChunk 52 15 15 6 67 3 8 cML_endProjug173 rIL_endProjug173 70 4 0 75635 1174578 = (75635, 1174578) := by decide +kernel
theorem endProjug173 : pluckerUGFast 52 15 15 6 67 3 = (75635, 1174578) := by
  apply pluckerUGFast_of_chunk cMF_endProjug173 root_endProjug173 cm_endProjug173 rl_endProjug173
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, endProjug173_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, endProjug173_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, endProjug173_2]
  exact endProjug173_3


end Koala7039.Projection

end BundlePiece2
