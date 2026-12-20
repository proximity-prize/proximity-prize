import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
namespace Koala7039.Projection
open Koala7000.MiddleBanks
def device3 : Device := ⟨⟨180, 247, 70, 70, 26, 70, 796⟩, 25000000, 26⟩

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 648, 675, 702, 729, 756, 783, 810, 837, 864, 890, 915, 939, 962, 984, 1005, 1025, 1044, 1062, 1079, 1095, 1110, 1124, 1137, 1149, 1160, 1170, 1179, 1187, 1194, 1200, 1205, 1209, 1212, 1214]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 587, 628, 669, 711, 753, 796, 839, 883, 927, 972, 1017, 1063, 1109, 1156, 1203]
private theorem hMF_z3 : cFastB 70 70 26 317 70 70 = 1215 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 1215 = 34 := by decide +kernel
private theorem hML_z3 : buildCMid 70 70 26 317 (nmin (247 + 1) 70) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 26 1215 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 247 70 70 26 317 26 34 cML_z3 rIL_z3 1215 40 347 0 0 = (1210601, 36324629) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 247 70 70 26 317 26 34 cML_z3 rIL_z3 1215 40 307 1210601 36324629 = (7792611, 271137946) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 247 70 70 26 317 26 34 cML_z3 rIL_z3 1215 40 267 7792611 271137946 = (14998085, 734298462) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 247 70 70 26 317 26 34 cML_z3 rIL_z3 1215 40 227 14998085 734298462 = (20259625, 1282061302) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 247 70 70 26 317 26 34 cML_z3 rIL_z3 1215 40 187 20259625 1282061302 = (23577165, 1758915342) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 247 70 70 26 317 26 34 cML_z3 rIL_z3 1215 40 147 23577165 1758915342 = (24958850, 2010861718) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 247 70 70 26 317 26 34 cML_z3 rIL_z3 1215 40 107 24958850 2010861718 = (25052324, 2031199472) := by decide +kernel
private theorem hPK_z3_7 : pluckerChunk 247 70 70 26 317 26 34 cML_z3 rIL_z3 1215 40 67 25052324 2031199472 = (25052324, 2031199472) := by decide +kernel
private theorem hPK_z3_8 : pluckerChunk 247 70 70 26 317 26 34 cML_z3 rIL_z3 1215 40 27 25052324 2031199472 = (25052324, 2031199472) := by decide +kernel
private theorem hPK_z3_9 : pluckerChunk 247 70 70 26 317 26 34 cML_z3 rIL_z3 1215 27 0 25052324 2031199472 = (25052324, 2031199472) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 247 70 70 26 317 26 = (25052324, 2031199472) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 70 + 317 = 40 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 347 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_6]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_7]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_8]
  exact hPK_z3_9
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 648, 675, 702, 729, 756, 783, 810, 837, 864, 890, 915, 939, 962, 984, 1005, 1025, 1044, 1062, 1079, 1095, 1110, 1124, 1137, 1149, 1160, 1170, 1179, 1187, 1194, 1200, 1205, 1209, 1212, 1214]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200]
private theorem hMF_v3 : cFastB 70 70 26 317 70 70 = 1215 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 1215 = 34 := by decide +kernel
private theorem hML_v3 : buildCMid 70 70 26 317 (nmin (247 + 1) 70) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 70 1215 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 247 70 70 26 = (258795, 36350775, 11445732) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 180 70 70 26 80 168 0 = 593045 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 180 70 70 26 80 88 593045 = 5858240 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 180 70 70 26 80 8 5858240 = 13639595 := by decide +kernel
private theorem hTR_v3_3 : triRankChunk 180 70 70 26 8 0 13639595 = 13660565 := by decide +kernel
private theorem hTR_v3 : triRankFastB 180 247 70 70 26 = 13660565 := by
  apply triRankFastB_of_chunk
  rw [show 247 + 1 = 80 + 168 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 168 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_2]
  exact hTR_v3_3
private theorem hPK_v3_0 : pluckerChunk 247 70 70 26 317 70 34 cML_v3 rIL_v3 1215 40 347 0 0 = (948801, 70224957) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 247 70 70 26 317 70 34 cML_v3 rIL_v3 1215 40 307 948801 70224957 = (5934708, 468086287) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 247 70 70 26 317 70 34 cML_v3 rIL_v3 1215 40 267 5934708 468086287 = (10980808, 1015873687) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 247 70 70 26 317 70 34 cML_v3 rIL_v3 1215 40 227 10980808 1015873687 = (14082908, 1475517087) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 247 70 70 26 317 70 34 cML_v3 rIL_v3 1215 40 187 14082908 1475517087 = (15258498, 1694843577) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 247 70 70 26 317 70 34 cML_v3 rIL_v3 1215 40 147 15258498 1694843577 = (15304533, 1705082219) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 247 70 70 26 317 70 34 cML_v3 rIL_v3 1215 40 107 15304533 1705082219 = (15304533, 1705082219) := by decide +kernel
private theorem hPK_v3_7 : pluckerChunk 247 70 70 26 317 70 34 cML_v3 rIL_v3 1215 40 67 15304533 1705082219 = (15304533, 1705082219) := by decide +kernel
private theorem hPK_v3_8 : pluckerChunk 247 70 70 26 317 70 34 cML_v3 rIL_v3 1215 40 27 15304533 1705082219 = (15304533, 1705082219) := by decide +kernel
private theorem hPK_v3_9 : pluckerChunk 247 70 70 26 317 70 34 cML_v3 rIL_v3 1215 27 0 15304533 1705082219 = (15304533, 1705082219) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 247 70 70 26 317 70 = (15304533, 1705082219) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 70 + 317 = 40 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 347 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_6]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_7]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_8]
  exact hPK_v3_9

theorem checked3_2601 : proved 2601 2900 device3 := by
  change skewCheck 2601 2900 25000000 26 ⟨180, 247, 70, 70, 26, 70, 796⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

def device8 : Device := ⟨⟨114, 156, 47, 47, 18, 18, 154⟩, 8500000, 18⟩

private def cML_z8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 417, 434, 450, 465, 479, 492, 504, 515, 525, 534, 542, 549, 555, 560, 564, 567, 569]
private def rIL_z8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543]
private theorem hMF_z8 : cFastB 47 47 18 203 47 47 = 570 := by decide +kernel
private theorem hsB_z8 : Nat.sqrt 570 = 23 := by decide +kernel
private theorem hML_z8 : buildCMid 47 47 18 203 (nmin (156 + 1) 47) 0 = cML_z8 := by decide +kernel
private theorem hRL_z8 : buildRInf 18 570 200 1 = rIL_z8 := by decide +kernel
private theorem hPK_z8_0 : pluckerChunk 156 47 47 18 203 18 23 cML_z8 rIL_z8 570 40 210 0 0 = (716375, 15783671) := by decide +kernel
private theorem hPK_z8_1 : pluckerChunk 156 47 47 18 203 18 23 cML_z8 rIL_z8 570 40 170 716375 15783671 = (2853808, 94647896) := by decide +kernel
private theorem hPK_z8_2 : pluckerChunk 156 47 47 18 203 18 23 cML_z8 rIL_z8 570 40 130 2853808 94647896 = (4145048, 191530396) := by decide +kernel
private theorem hPK_z8_3 : pluckerChunk 156 47 47 18 203 18 23 cML_z8 rIL_z8 570 40 90 4145048 191530396 = (4538924, 235333915) := by decide +kernel
private theorem hPK_z8_4 : pluckerChunk 156 47 47 18 203 18 23 cML_z8 rIL_z8 570 40 50 4538924 235333915 = (4540600, 235578891) := by decide +kernel
private theorem hPK_z8_5 : pluckerChunk 156 47 47 18 203 18 23 cML_z8 rIL_z8 570 40 10 4540600 235578891 = (4540600, 235578891) := by decide +kernel
private theorem hPK_z8_6 : pluckerChunk 156 47 47 18 203 18 23 cML_z8 rIL_z8 570 10 0 4540600 235578891 = (4540600, 235578891) := by decide +kernel
private theorem hPK_z8 : pluckerUGFast 156 47 47 18 203 18 = (4540600, 235578891) := by
  apply pluckerUGFast_of_chunk hMF_z8 hsB_z8 hML_z8 hRL_z8
  rw [show 47 + 203 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_0]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_1]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_2]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_3]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_4]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_5]
  exact hPK_z8_6
private def cML_v8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 417, 434, 450, 465, 479, 492, 504, 515, 525, 534, 542, 549, 555, 560, 564, 567, 569]
private def rIL_v8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543]
private theorem hMF_v8 : cFastB 47 47 18 203 47 47 = 570 := by decide +kernel
private theorem hsB_v8 : Nat.sqrt 570 = 23 := by decide +kernel
private theorem hML_v8 : buildCMid 47 47 18 203 (nmin (156 + 1) 47) 0 = cML_v8 := by decide +kernel
private theorem hRL_v8 : buildRInf 18 570 200 1 = rIL_v8 := by decide +kernel
private theorem hTS_v8 : triStatsFast 156 47 47 18 = (76095, 6799625, 2261095) := by decide +kernel
private theorem hTR_v8_0 : triRankChunk 114 47 47 18 80 77 0 = 543433 := by decide +kernel
private theorem hTR_v8_1 : triRankChunk 114 47 47 18 77 0 543433 = 2532869 := by decide +kernel
private theorem hTR_v8 : triRankFastB 114 156 47 47 18 = 2532869 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_v8_0]
  exact hTR_v8_1
private theorem hPK_v8_0 : pluckerChunk 156 47 47 18 203 18 23 cML_v8 rIL_v8 570 40 210 0 0 = (716375, 15783671) := by decide +kernel
private theorem hPK_v8_1 : pluckerChunk 156 47 47 18 203 18 23 cML_v8 rIL_v8 570 40 170 716375 15783671 = (2853808, 94647896) := by decide +kernel
private theorem hPK_v8_2 : pluckerChunk 156 47 47 18 203 18 23 cML_v8 rIL_v8 570 40 130 2853808 94647896 = (4145048, 191530396) := by decide +kernel
private theorem hPK_v8_3 : pluckerChunk 156 47 47 18 203 18 23 cML_v8 rIL_v8 570 40 90 4145048 191530396 = (4538924, 235333915) := by decide +kernel
private theorem hPK_v8_4 : pluckerChunk 156 47 47 18 203 18 23 cML_v8 rIL_v8 570 40 50 4538924 235333915 = (4540600, 235578891) := by decide +kernel
private theorem hPK_v8_5 : pluckerChunk 156 47 47 18 203 18 23 cML_v8 rIL_v8 570 40 10 4540600 235578891 = (4540600, 235578891) := by decide +kernel
private theorem hPK_v8_6 : pluckerChunk 156 47 47 18 203 18 23 cML_v8 rIL_v8 570 10 0 4540600 235578891 = (4540600, 235578891) := by decide +kernel
private theorem hPK_v8 : pluckerUGFast 156 47 47 18 203 18 = (4540600, 235578891) := by
  apply pluckerUGFast_of_chunk hMF_v8 hsB_v8 hML_v8 hRL_v8
  rw [show 47 + 203 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_0]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_1]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_2]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_3]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_4]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_5]
  exact hPK_v8_6

theorem checked8_2601 : proved 2601 2900 device8 := by
  change skewCheck 2601 2900 8500000 18 ⟨114, 156, 47, 47, 18, 18, 154⟩ = true
  exact skewCheck_of_vals hTS_v8 hTR_v8 hPK_z8 hPK_v8 (by decide +kernel)

def device13 : Device := ⟨⟨86, 118, 34, 34, 12, 10, 146⟩, 25000, 12⟩

private def cML_z13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 233, 244, 254, 263, 271, 278, 284, 289, 293, 296, 298]
private def rIL_z13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295]
private theorem hMF_z13 : cFastB 34 34 12 152 34 34 = 299 := by decide +kernel
private theorem hsB_z13 : Nat.sqrt 299 = 17 := by decide +kernel
private theorem hML_z13 : buildCMid 34 34 12 152 (nmin (118 + 1) 34) 0 = cML_z13 := by decide +kernel
private theorem hRL_z13 : buildRInf 12 299 200 1 = rIL_z13 := by decide +kernel
private theorem hPK_z13_0 : pluckerChunk 118 34 34 12 152 12 17 cML_z13 rIL_z13 299 40 146 0 0 = (480888, 8128725) := by decide +kernel
private theorem hPK_z13_1 : pluckerChunk 118 34 34 12 152 12 17 cML_z13 rIL_z13 299 40 106 480888 8128725 = (1193543, 36957142) := by decide +kernel
private theorem hPK_z13_2 : pluckerChunk 118 34 34 12 152 12 17 cML_z13 rIL_z13 299 40 66 1193543 36957142 = (1430204, 55092112) := by decide +kernel
private theorem hPK_z13_3 : pluckerChunk 118 34 34 12 152 12 17 cML_z13 rIL_z13 299 40 26 1430204 55092112 = (1431558, 55239599) := by decide +kernel
private theorem hPK_z13_4 : pluckerChunk 118 34 34 12 152 12 17 cML_z13 rIL_z13 299 26 0 1431558 55239599 = (1431558, 55239599) := by decide +kernel
private theorem hPK_z13 : pluckerUGFast 118 34 34 12 152 12 = (1431558, 55239599) := by
  apply pluckerUGFast_of_chunk hMF_z13 hsB_z13 hML_z13 hRL_z13
  rw [show 34 + 152 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_z13_0]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_z13_1]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_z13_2]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_z13_3]
  exact hPK_z13_4
private def cML_v13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 233, 244, 254, 263, 271, 278, 284, 289, 293, 296, 298]
private def rIL_v13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297]
private theorem hMF_v13 : cFastB 34 34 12 152 34 34 = 299 := by decide +kernel
private theorem hsB_v13 : Nat.sqrt 299 = 17 := by decide +kernel
private theorem hML_v13 : buildCMid 34 34 12 152 (nmin (118 + 1) 34) 0 = cML_v13 := by decide +kernel
private theorem hRL_v13 : buildRInf 10 299 200 1 = rIL_v13 := by decide +kernel
private theorem hTS_v13 : triStatsFast 118 34 34 12 = (30498, 2049944, 646984) := by decide +kernel
private theorem hTR_v13_0 : triRankChunk 86 34 34 12 80 39 0 = 377961 := by decide +kernel
private theorem hTR_v13_1 : triRankChunk 86 34 34 12 39 0 377961 = 771445 := by decide +kernel
private theorem hTR_v13 : triRankFastB 86 118 34 34 12 = 771445 := by
  apply triRankFastB_of_chunk
  rw [show 118 + 1 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_v13_0]
  exact hTR_v13_1
private theorem hPK_v13_0 : pluckerChunk 118 34 34 12 152 10 17 cML_v13 rIL_v13 299 40 146 0 0 = (492013, 7313381) := by decide +kernel
private theorem hPK_v13_1 : pluckerChunk 118 34 34 12 152 10 17 cML_v13 rIL_v13 299 40 106 492013 7313381 = (1232629, 35578747) := by decide +kernel
private theorem hPK_v13_2 : pluckerChunk 118 34 34 12 152 10 17 cML_v13 rIL_v13 299 40 66 1232629 35578747 = (1496185, 55281663) := by decide +kernel
private theorem hPK_v13_3 : pluckerChunk 118 34 34 12 152 10 17 cML_v13 rIL_v13 299 40 26 1496185 55281663 = (1499630, 55647482) := by decide +kernel
private theorem hPK_v13_4 : pluckerChunk 118 34 34 12 152 10 17 cML_v13 rIL_v13 299 26 0 1499630 55647482 = (1499630, 55647482) := by decide +kernel
private theorem hPK_v13 : pluckerUGFast 118 34 34 12 152 10 = (1499630, 55647482) := by
  apply pluckerUGFast_of_chunk hMF_v13 hsB_v13 hML_v13 hRL_v13
  rw [show 34 + 152 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_v13_0]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_v13_1]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_v13_2]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_v13_3]
  exact hPK_v13_4

theorem checked13_2601 : proved 2601 2900 device13 := by
  change skewCheck 2601 2900 25000 12 ⟨86, 118, 34, 34, 12, 10, 146⟩ = true
  exact skewCheck_of_vals hTS_v13 hTR_v13 hPK_z13 hPK_v13 (by decide +kernel)

def device18 : Device := ⟨⟨43, 59, 16, 16, 6, 1, 1026⟩, 8500000, 6⟩

private def cML_z18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_z18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69]
private theorem hMF_z18 : cFastB 16 16 6 75 16 16 = 77 := by decide +kernel
private theorem hsB_z18 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem hML_z18 : buildCMid 16 16 6 75 (nmin (59 + 1) 16) 0 = cML_z18 := by decide +kernel
private theorem hRL_z18 : buildRInf 6 77 200 1 = rIL_z18 := by decide +kernel
private theorem hPK_z18_0 : pluckerChunk 59 16 16 6 75 6 8 cML_z18 rIL_z18 77 40 51 0 0 = (79347, 1268882) := by decide +kernel
private theorem hPK_z18_1 : pluckerChunk 59 16 16 6 75 6 8 cML_z18 rIL_z18 77 40 11 79347 1268882 = (94779, 1875694) := by decide +kernel
private theorem hPK_z18_2 : pluckerChunk 59 16 16 6 75 6 8 cML_z18 rIL_z18 77 11 0 94779 1875694 = (94779, 1875694) := by decide +kernel
private theorem hPK_z18 : pluckerUGFast 59 16 16 6 75 6 = (94779, 1875694) := by
  apply pluckerUGFast_of_chunk hMF_z18 hsB_z18 hML_z18 hRL_z18
  rw [show 16 + 75 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z18_0]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z18_1]
  exact hPK_z18_2
private def cML_v18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_v18 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_v18 : cFastB 16 16 6 75 16 16 = 77 := by decide +kernel
private theorem hsB_v18 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem hML_v18 : buildCMid 16 16 6 75 (nmin (59 + 1) 16) 0 = cML_v18 := by decide +kernel
private theorem hRL_v18 : buildRInf 1 77 200 1 = rIL_v18 := by decide +kernel
private theorem hTS_v18 : triStatsFast 59 16 16 6 = (4004, 133595, 40054) := by decide +kernel
private theorem hTR_v18_0 : triRankChunk 43 16 16 6 60 0 0 = 51625 := by decide +kernel
private theorem hTR_v18 : triRankFastB 43 59 16 16 6 = 51625 := by
  apply triRankFastB_of_chunk
  exact hTR_v18_0
private theorem hPK_v18_0 : pluckerChunk 59 16 16 6 75 1 8 cML_v18 rIL_v18 77 40 51 0 0 = (94529, 937781) := by decide +kernel
private theorem hPK_v18_1 : pluckerChunk 59 16 16 6 75 1 8 cML_v18 rIL_v18 77 40 11 94529 937781 = (123817, 1936777) := by decide +kernel
private theorem hPK_v18_2 : pluckerChunk 59 16 16 6 75 1 8 cML_v18 rIL_v18 77 11 0 123817 1936777 = (123817, 1936777) := by decide +kernel
private theorem hPK_v18 : pluckerUGFast 59 16 16 6 75 1 = (123817, 1936777) := by
  apply pluckerUGFast_of_chunk hMF_v18 hsB_v18 hML_v18 hRL_v18
  rw [show 16 + 75 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v18_0]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v18_1]
  exact hPK_v18_2

theorem checked18_2601 : proved 2601 2900 device18 := by
  change skewCheck 2601 2900 8500000 6 ⟨43, 59, 16, 16, 6, 1, 1026⟩ = true
  exact skewCheck_of_vals hTS_v18 hTR_v18 hPK_z18 hPK_v18 (by decide +kernel)


end Koala7039.Projection
