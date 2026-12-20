import ProximityPrize.SubmissionLower.ScaledRange7039P5Refit7040Rows5
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP5_36 : Device := ⟨⟨169,231,70,70,29,99,531⟩, 599, 5⟩
private theorem refitP5_36_stats : triStatsFast 231 70 70 29 = (248220, 32873505, 11121865) := by decide +kernel
private theorem refitP5_36_rank_0 : triRankChunk 169 70 70 29 70 162 0 = 490278 := by decide +kernel
private theorem refitP5_36_rank_1 : triRankChunk 169 70 70 29 70 92 490278 = 4464060 := by decide +kernel
private theorem refitP5_36_rank_2 : triRankChunk 169 70 70 29 70 22 4464060 = 11906557 := by decide +kernel
private theorem refitP5_36_rank_3 : triRankChunk 169 70 70 29 22 0 11906557 = 12216735 := by decide +kernel
private theorem refitP5_36_rank : triRankFastB 169 231 70 70 29 = 12216735 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 70 + 162 by decide, triRankChunk_add, Nat.zero_add, refitP5_36_rank_0]
  rw [show 162 = 70 + 92 by decide, triRankChunk_add, Nat.zero_add, refitP5_36_rank_1]
  rw [show 92 = 70 + 22 by decide, triRankChunk_add, Nat.zero_add, refitP5_36_rank_2]
  exact refitP5_36_rank_3
private def cML_refitP5_36_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 795, 825, 854, 882, 909, 935, 960, 984, 1007, 1029, 1050, 1070, 1089, 1107, 1124, 1140, 1155, 1169, 1182, 1194, 1205, 1215, 1224, 1232, 1239, 1245, 1250, 1254, 1257, 1259]
private def rIL_refitP5_36_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200]
private theorem cMF_refitP5_36_v : cFastB 70 70 29 301 70 70 = 1260 := by decide +kernel
private theorem root_refitP5_36_v : Nat.sqrt 1260 = 35 := by decide +kernel
private theorem cm_refitP5_36_v : buildCMid 70 70 29 301 (nmin (231 + 1) 70) 0 = cML_refitP5_36_v := by decide +kernel
private theorem rl_refitP5_36_v : buildRInf 99 1260 200 1 = rIL_refitP5_36_v := by decide +kernel
private theorem refitP5_36_v_0 : pluckerChunk 231 70 70 29 301 99 35 cML_refitP5_36_v rIL_refitP5_36_v 1260 26 345 0 0 = (208985, 21282400) := by decide +kernel
private theorem refitP5_36_v_1 : pluckerChunk 231 70 70 29 301 99 35 cML_refitP5_36_v rIL_refitP5_36_v 1260 26 319 208985 21282400 = (1389645, 144622428) := by decide +kernel
private theorem refitP5_36_v_2 : pluckerChunk 231 70 70 29 301 99 35 cML_refitP5_36_v rIL_refitP5_36_v 1260 26 293 1389645 144622428 = (3913953, 419469522) := by decide +kernel
private theorem refitP5_36_v_3 : pluckerChunk 231 70 70 29 301 99 35 cML_refitP5_36_v rIL_refitP5_36_v 1260 26 267 3913953 419469522 = (6152035, 707730396) := by decide +kernel
private theorem refitP5_36_v_4 : pluckerChunk 231 70 70 29 301 99 35 cML_refitP5_36_v rIL_refitP5_36_v 1260 26 241 6152035 707730396 = (7538355, 922428780) := by decide +kernel
private theorem refitP5_36_v_5 : pluckerChunk 231 70 70 29 301 99 35 cML_refitP5_36_v rIL_refitP5_36_v 1260 26 215 7538355 922428780 = (8093651, 1022955837) := by decide +kernel
private theorem refitP5_36_v_6 : pluckerChunk 231 70 70 29 301 99 35 cML_refitP5_36_v rIL_refitP5_36_v 1260 26 189 8093651 1022955837 = (8138515, 1032222576) := by decide +kernel
private theorem refitP5_36_v_7 : pluckerChunk 231 70 70 29 301 99 35 cML_refitP5_36_v rIL_refitP5_36_v 1260 26 163 8138515 1032222576 = (8138515, 1032222576) := by decide +kernel
private theorem refitP5_36_v_8 : pluckerChunk 231 70 70 29 301 99 35 cML_refitP5_36_v rIL_refitP5_36_v 1260 26 137 8138515 1032222576 = (8138515, 1032222576) := by decide +kernel
private theorem refitP5_36_v_9 : pluckerChunk 231 70 70 29 301 99 35 cML_refitP5_36_v rIL_refitP5_36_v 1260 26 111 8138515 1032222576 = (8138515, 1032222576) := by decide +kernel
private theorem refitP5_36_v_10 : pluckerChunk 231 70 70 29 301 99 35 cML_refitP5_36_v rIL_refitP5_36_v 1260 26 85 8138515 1032222576 = (8138515, 1032222576) := by decide +kernel
private theorem refitP5_36_v_11 : pluckerChunk 231 70 70 29 301 99 35 cML_refitP5_36_v rIL_refitP5_36_v 1260 26 59 8138515 1032222576 = (8138515, 1032222576) := by decide +kernel
private theorem refitP5_36_v_12 : pluckerChunk 231 70 70 29 301 99 35 cML_refitP5_36_v rIL_refitP5_36_v 1260 26 33 8138515 1032222576 = (8138515, 1032222576) := by decide +kernel
private theorem refitP5_36_v_13 : pluckerChunk 231 70 70 29 301 99 35 cML_refitP5_36_v rIL_refitP5_36_v 1260 26 7 8138515 1032222576 = (8138515, 1032222576) := by decide +kernel
private theorem refitP5_36_v_14 : pluckerChunk 231 70 70 29 301 99 35 cML_refitP5_36_v rIL_refitP5_36_v 1260 7 0 8138515 1032222576 = (8138515, 1032222576) := by decide +kernel
private theorem refitP5_36_v : pluckerUGFast 231 70 70 29 301 99 = (8138515, 1032222576) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_36_v root_refitP5_36_v cm_refitP5_36_v rl_refitP5_36_v
  rw [show 70 + 301 = 26 + 345 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_v_0]
  rw [show 345 = 26 + 319 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_v_1]
  rw [show 319 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_v_2]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_v_3]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_v_4]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_v_5]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_v_6]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_v_7]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_v_8]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_v_9]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_v_10]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_v_11]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_v_12]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_v_13]
  exact refitP5_36_v_14
private def cML_refitP5_36_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 795, 825, 854, 882, 909, 935, 960, 984, 1007, 1029, 1050, 1070, 1089, 1107, 1124, 1140, 1155, 1169, 1182, 1194, 1205, 1215, 1224, 1232, 1239, 1245, 1250, 1254, 1257, 1259]
private def rIL_refitP5_36_u : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251]
private theorem cMF_refitP5_36_u : cFastB 70 70 29 301 70 70 = 1260 := by decide +kernel
private theorem root_refitP5_36_u : Nat.sqrt 1260 = 35 := by decide +kernel
private theorem cm_refitP5_36_u : buildCMid 70 70 29 301 (nmin (231 + 1) 70) 0 = cML_refitP5_36_u := by decide +kernel
private theorem rl_refitP5_36_u : buildRInf 5 1260 200 1 = rIL_refitP5_36_u := by decide +kernel
private theorem refitP5_36_u_0 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_36_u rIL_refitP5_36_u 1260 26 345 0 0 = (371511, 2907750) := by decide +kernel
private theorem refitP5_36_u_1 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_36_u rIL_refitP5_36_u 1260 26 319 371511 2907750 = (2588427, 25947240) := by decide +kernel
private theorem refitP5_36_u_2 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_36_u rIL_refitP5_36_u 1260 26 293 2588427 25947240 = (7731430, 97899768) := by decide +kernel
private theorem refitP5_36_u_3 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_36_u rIL_refitP5_36_u 1260 26 267 7731430 97899768 = (13300335, 248154237) := by decide +kernel
private theorem refitP5_36_u_4 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_36_u rIL_refitP5_36_u 1260 26 241 13300335 248154237 = (18127516, 485861314) := by decide +kernel
private theorem refitP5_36_u_5 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_36_u rIL_refitP5_36_u 1260 26 215 18127516 485861314 = (22110040, 784076218) := by decide +kernel
private theorem refitP5_36_u_6 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_36_u rIL_refitP5_36_u 1260 26 189 22110040 784076218 = (25240804, 1099439890) := by decide +kernel
private theorem refitP5_36_u_7 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_36_u rIL_refitP5_36_u 1260 26 163 25240804 1099439890 = (27519808, 1387660810) := by decide +kernel
private theorem refitP5_36_u_8 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_36_u rIL_refitP5_36_u 1260 26 137 27519808 1387660810 = (28947307, 1604489767) := by decide +kernel
private theorem refitP5_36_u_9 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_36_u rIL_refitP5_36_u 1260 26 111 28947307 1604489767 = (29578652, 1716044979) := by decide +kernel
private theorem refitP5_36_u_10 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_36_u rIL_refitP5_36_u 1260 26 85 29578652 1716044979 = (29688970, 1738168726) := by decide +kernel
private theorem refitP5_36_u_11 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_36_u rIL_refitP5_36_u 1260 26 59 29688970 1738168726 = (29688979, 1738170792) := by decide +kernel
private theorem refitP5_36_u_12 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_36_u rIL_refitP5_36_u 1260 26 33 29688979 1738170792 = (29688979, 1738170792) := by decide +kernel
private theorem refitP5_36_u_13 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_36_u rIL_refitP5_36_u 1260 26 7 29688979 1738170792 = (29688979, 1738170792) := by decide +kernel
private theorem refitP5_36_u_14 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_36_u rIL_refitP5_36_u 1260 7 0 29688979 1738170792 = (29688979, 1738170792) := by decide +kernel
private theorem refitP5_36_u : pluckerUGFast 231 70 70 29 301 5 = (29688979, 1738170792) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_36_u root_refitP5_36_u cm_refitP5_36_u rl_refitP5_36_u
  rw [show 70 + 301 = 26 + 345 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_u_0]
  rw [show 345 = 26 + 319 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_u_1]
  rw [show 319 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_u_2]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_u_3]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_u_4]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_u_5]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_u_6]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_u_7]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_u_8]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_u_9]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_u_10]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_u_11]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_u_12]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, refitP5_36_u_13]
  exact refitP5_36_u_14
theorem refitP5_36_checked2601_2900 : proved 2601 2900 refitP5_36 := by
  change skewCheck 2601 2900 599 5 ⟨169,231,70,70,29,99,531⟩ = true
  exact skewCheck_of_vals refitP5_36_stats refitP5_36_rank refitP5_36_u refitP5_36_v (by decide +kernel)

def refitP5_37 : Device := ⟨⟨169,231,70,70,29,70,206⟩, 599, 5⟩
private theorem refitP5_37_stats : triStatsFast 231 70 70 29 = (248220, 32873505, 11121865) := by decide +kernel
private theorem refitP5_37_rank_0 : triRankChunk 169 70 70 29 70 162 0 = 490278 := by decide +kernel
private theorem refitP5_37_rank_1 : triRankChunk 169 70 70 29 70 92 490278 = 4464060 := by decide +kernel
private theorem refitP5_37_rank_2 : triRankChunk 169 70 70 29 70 22 4464060 = 11906557 := by decide +kernel
private theorem refitP5_37_rank_3 : triRankChunk 169 70 70 29 22 0 11906557 = 12216735 := by decide +kernel
private theorem refitP5_37_rank : triRankFastB 169 231 70 70 29 = 12216735 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 70 + 162 by decide, triRankChunk_add, Nat.zero_add, refitP5_37_rank_0]
  rw [show 162 = 70 + 92 by decide, triRankChunk_add, Nat.zero_add, refitP5_37_rank_1]
  rw [show 92 = 70 + 22 by decide, triRankChunk_add, Nat.zero_add, refitP5_37_rank_2]
  exact refitP5_37_rank_3
private def cML_refitP5_37_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 795, 825, 854, 882, 909, 935, 960, 984, 1007, 1029, 1050, 1070, 1089, 1107, 1124, 1140, 1155, 1169, 1182, 1194, 1205, 1215, 1224, 1232, 1239, 1245, 1250, 1254, 1257, 1259]
private def rIL_refitP5_37_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200]
private theorem cMF_refitP5_37_v : cFastB 70 70 29 301 70 70 = 1260 := by decide +kernel
private theorem root_refitP5_37_v : Nat.sqrt 1260 = 35 := by decide +kernel
private theorem cm_refitP5_37_v : buildCMid 70 70 29 301 (nmin (231 + 1) 70) 0 = cML_refitP5_37_v := by decide +kernel
private theorem rl_refitP5_37_v : buildRInf 70 1260 200 1 = rIL_refitP5_37_v := by decide +kernel
private theorem refitP5_37_v_0 : pluckerChunk 231 70 70 29 301 70 35 cML_refitP5_37_v rIL_refitP5_37_v 1260 26 345 0 0 = (259126, 18872790) := by decide +kernel
private theorem refitP5_37_v_1 : pluckerChunk 231 70 70 29 301 70 35 cML_refitP5_37_v rIL_refitP5_37_v 1260 26 319 259126 18872790 = (1759482, 132049275) := by decide +kernel
private theorem refitP5_37_v_2 : pluckerChunk 231 70 70 29 301 70 35 cML_refitP5_37_v rIL_refitP5_37_v 1260 26 293 1759482 132049275 = (5085698, 397419198) := by decide +kernel
private theorem refitP5_37_v_3 : pluckerChunk 231 70 70 29 301 70 35 cML_refitP5_37_v rIL_refitP5_37_v 1260 26 267 5085698 397419198 = (8273820, 715478036) := by decide +kernel
private theorem refitP5_37_v_4 : pluckerChunk 231 70 70 29 301 70 35 cML_refitP5_37_v rIL_refitP5_37_v 1260 26 241 8273820 715478036 = (10610180, 1009376706) := by decide +kernel
private theorem refitP5_37_v_5 : pluckerChunk 231 70 70 29 301 70 35 cML_refitP5_37_v rIL_refitP5_37_v 1260 26 215 10610180 1009376706 = (12094780, 1234823610) := by decide +kernel
private theorem refitP5_37_v_6 : pluckerChunk 231 70 70 29 301 70 35 cML_refitP5_37_v rIL_refitP5_37_v 1260 26 189 12094780 1234823610 = (12739775, 1349639286) := by decide +kernel
private theorem refitP5_37_v_7 : pluckerChunk 231 70 70 29 301 70 35 cML_refitP5_37_v rIL_refitP5_37_v 1260 26 163 12739775 1349639286 = (12811430, 1364215881) := by decide +kernel
private theorem refitP5_37_v_8 : pluckerChunk 231 70 70 29 301 70 35 cML_refitP5_37_v rIL_refitP5_37_v 1260 26 137 12811430 1364215881 = (12811430, 1364215881) := by decide +kernel
private theorem refitP5_37_v_9 : pluckerChunk 231 70 70 29 301 70 35 cML_refitP5_37_v rIL_refitP5_37_v 1260 26 111 12811430 1364215881 = (12811430, 1364215881) := by decide +kernel
private theorem refitP5_37_v_10 : pluckerChunk 231 70 70 29 301 70 35 cML_refitP5_37_v rIL_refitP5_37_v 1260 26 85 12811430 1364215881 = (12811430, 1364215881) := by decide +kernel
private theorem refitP5_37_v_11 : pluckerChunk 231 70 70 29 301 70 35 cML_refitP5_37_v rIL_refitP5_37_v 1260 26 59 12811430 1364215881 = (12811430, 1364215881) := by decide +kernel
private theorem refitP5_37_v_12 : pluckerChunk 231 70 70 29 301 70 35 cML_refitP5_37_v rIL_refitP5_37_v 1260 26 33 12811430 1364215881 = (12811430, 1364215881) := by decide +kernel
private theorem refitP5_37_v_13 : pluckerChunk 231 70 70 29 301 70 35 cML_refitP5_37_v rIL_refitP5_37_v 1260 26 7 12811430 1364215881 = (12811430, 1364215881) := by decide +kernel
private theorem refitP5_37_v_14 : pluckerChunk 231 70 70 29 301 70 35 cML_refitP5_37_v rIL_refitP5_37_v 1260 7 0 12811430 1364215881 = (12811430, 1364215881) := by decide +kernel
private theorem refitP5_37_v : pluckerUGFast 231 70 70 29 301 70 = (12811430, 1364215881) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_37_v root_refitP5_37_v cm_refitP5_37_v rl_refitP5_37_v
  rw [show 70 + 301 = 26 + 345 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_v_0]
  rw [show 345 = 26 + 319 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_v_1]
  rw [show 319 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_v_2]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_v_3]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_v_4]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_v_5]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_v_6]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_v_7]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_v_8]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_v_9]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_v_10]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_v_11]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_v_12]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_v_13]
  exact refitP5_37_v_14
private def cML_refitP5_37_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 795, 825, 854, 882, 909, 935, 960, 984, 1007, 1029, 1050, 1070, 1089, 1107, 1124, 1140, 1155, 1169, 1182, 1194, 1205, 1215, 1224, 1232, 1239, 1245, 1250, 1254, 1257, 1259]
private def rIL_refitP5_37_u : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251]
private theorem cMF_refitP5_37_u : cFastB 70 70 29 301 70 70 = 1260 := by decide +kernel
private theorem root_refitP5_37_u : Nat.sqrt 1260 = 35 := by decide +kernel
private theorem cm_refitP5_37_u : buildCMid 70 70 29 301 (nmin (231 + 1) 70) 0 = cML_refitP5_37_u := by decide +kernel
private theorem rl_refitP5_37_u : buildRInf 5 1260 200 1 = rIL_refitP5_37_u := by decide +kernel
private theorem refitP5_37_u_0 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_37_u rIL_refitP5_37_u 1260 26 345 0 0 = (371511, 2907750) := by decide +kernel
private theorem refitP5_37_u_1 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_37_u rIL_refitP5_37_u 1260 26 319 371511 2907750 = (2588427, 25947240) := by decide +kernel
private theorem refitP5_37_u_2 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_37_u rIL_refitP5_37_u 1260 26 293 2588427 25947240 = (7731430, 97899768) := by decide +kernel
private theorem refitP5_37_u_3 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_37_u rIL_refitP5_37_u 1260 26 267 7731430 97899768 = (13300335, 248154237) := by decide +kernel
private theorem refitP5_37_u_4 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_37_u rIL_refitP5_37_u 1260 26 241 13300335 248154237 = (18127516, 485861314) := by decide +kernel
private theorem refitP5_37_u_5 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_37_u rIL_refitP5_37_u 1260 26 215 18127516 485861314 = (22110040, 784076218) := by decide +kernel
private theorem refitP5_37_u_6 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_37_u rIL_refitP5_37_u 1260 26 189 22110040 784076218 = (25240804, 1099439890) := by decide +kernel
private theorem refitP5_37_u_7 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_37_u rIL_refitP5_37_u 1260 26 163 25240804 1099439890 = (27519808, 1387660810) := by decide +kernel
private theorem refitP5_37_u_8 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_37_u rIL_refitP5_37_u 1260 26 137 27519808 1387660810 = (28947307, 1604489767) := by decide +kernel
private theorem refitP5_37_u_9 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_37_u rIL_refitP5_37_u 1260 26 111 28947307 1604489767 = (29578652, 1716044979) := by decide +kernel
private theorem refitP5_37_u_10 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_37_u rIL_refitP5_37_u 1260 26 85 29578652 1716044979 = (29688970, 1738168726) := by decide +kernel
private theorem refitP5_37_u_11 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_37_u rIL_refitP5_37_u 1260 26 59 29688970 1738168726 = (29688979, 1738170792) := by decide +kernel
private theorem refitP5_37_u_12 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_37_u rIL_refitP5_37_u 1260 26 33 29688979 1738170792 = (29688979, 1738170792) := by decide +kernel
private theorem refitP5_37_u_13 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_37_u rIL_refitP5_37_u 1260 26 7 29688979 1738170792 = (29688979, 1738170792) := by decide +kernel
private theorem refitP5_37_u_14 : pluckerChunk 231 70 70 29 301 5 35 cML_refitP5_37_u rIL_refitP5_37_u 1260 7 0 29688979 1738170792 = (29688979, 1738170792) := by decide +kernel
private theorem refitP5_37_u : pluckerUGFast 231 70 70 29 301 5 = (29688979, 1738170792) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_37_u root_refitP5_37_u cm_refitP5_37_u rl_refitP5_37_u
  rw [show 70 + 301 = 26 + 345 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_u_0]
  rw [show 345 = 26 + 319 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_u_1]
  rw [show 319 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_u_2]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_u_3]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_u_4]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_u_5]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_u_6]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_u_7]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_u_8]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_u_9]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_u_10]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_u_11]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_u_12]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, refitP5_37_u_13]
  exact refitP5_37_u_14
theorem refitP5_37_checked2601_2900 : proved 2601 2900 refitP5_37 := by
  change skewCheck 2601 2900 599 5 ⟨169,231,70,70,29,70,206⟩ = true
  exact skewCheck_of_vals refitP5_37_stats refitP5_37_rank refitP5_37_u refitP5_37_v (by decide +kernel)

def refitP5_38 : Device := ⟨⟨123,168,51,51,23,45,168⟩, 399, 3⟩
private theorem refitP5_38_stats : triStatsFast 168 51 51 23 = (99876, 9621968, 3283292) := by decide +kernel
private theorem refitP5_38_rank_0 : triRankChunk 123 51 51 23 70 99 0 = 402914 := by decide +kernel
private theorem refitP5_38_rank_1 : triRankChunk 123 51 51 23 70 29 402914 = 3131211 := by decide +kernel
private theorem refitP5_38_rank_2 : triRankChunk 123 51 51 23 29 0 3131211 = 3586341 := by decide +kernel
private theorem refitP5_38_rank : triRankFastB 123 168 51 51 23 = 3586341 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 70 + 99 by decide, triRankChunk_add, Nat.zero_add, refitP5_38_rank_0]
  rw [show 99 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, refitP5_38_rank_1]
  exact refitP5_38_rank_2
private def cML_refitP5_38_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_refitP5_38_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675]
private theorem cMF_refitP5_38_v : cFastB 51 51 23 219 51 51 = 696 := by decide +kernel
private theorem root_refitP5_38_v : Nat.sqrt 696 = 26 := by decide +kernel
private theorem cm_refitP5_38_v : buildCMid 51 51 23 219 (nmin (168 + 1) 51) 0 = cML_refitP5_38_v := by decide +kernel
private theorem rl_refitP5_38_v : buildRInf 45 696 200 1 = rIL_refitP5_38_v := by decide +kernel
private theorem refitP5_38_v_0 : pluckerChunk 168 51 51 23 219 45 26 cML_refitP5_38_v rIL_refitP5_38_v 696 26 244 0 0 = (193424, 9253180) := by decide +kernel
private theorem refitP5_38_v_1 : pluckerChunk 168 51 51 23 219 45 26 cML_refitP5_38_v rIL_refitP5_38_v 696 26 218 193424 9253180 = (1273488, 63792883) := by decide +kernel
private theorem refitP5_38_v_2 : pluckerChunk 168 51 51 23 219 45 26 cML_refitP5_38_v rIL_refitP5_38_v 696 26 192 1273488 63792883 = (2690650, 155746959) := by decide +kernel
private theorem refitP5_38_v_3 : pluckerChunk 168 51 51 23 219 45 26 cML_refitP5_38_v rIL_refitP5_38_v 696 26 166 2690650 155746959 = (3637180, 241643627) := by decide +kernel
private theorem refitP5_38_v_4 : pluckerChunk 168 51 51 23 219 45 26 cML_refitP5_38_v rIL_refitP5_38_v 696 26 140 3637180 241643627 = (4113364, 297027167) := by decide +kernel
private theorem refitP5_38_v_5 : pluckerChunk 168 51 51 23 219 45 26 cML_refitP5_38_v rIL_refitP5_38_v 696 26 114 4113364 297027167 = (4192750, 308138033) := by decide +kernel
private theorem refitP5_38_v_6 : pluckerChunk 168 51 51 23 219 45 26 cML_refitP5_38_v rIL_refitP5_38_v 696 26 88 4192750 308138033 = (4192750, 308138033) := by decide +kernel
private theorem refitP5_38_v_7 : pluckerChunk 168 51 51 23 219 45 26 cML_refitP5_38_v rIL_refitP5_38_v 696 26 62 4192750 308138033 = (4192750, 308138033) := by decide +kernel
private theorem refitP5_38_v_8 : pluckerChunk 168 51 51 23 219 45 26 cML_refitP5_38_v rIL_refitP5_38_v 696 26 36 4192750 308138033 = (4192750, 308138033) := by decide +kernel
private theorem refitP5_38_v_9 : pluckerChunk 168 51 51 23 219 45 26 cML_refitP5_38_v rIL_refitP5_38_v 696 26 10 4192750 308138033 = (4192750, 308138033) := by decide +kernel
private theorem refitP5_38_v_10 : pluckerChunk 168 51 51 23 219 45 26 cML_refitP5_38_v rIL_refitP5_38_v 696 10 0 4192750 308138033 = (4192750, 308138033) := by decide +kernel
private theorem refitP5_38_v : pluckerUGFast 168 51 51 23 219 45 = (4192750, 308138033) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_38_v root_refitP5_38_v cm_refitP5_38_v rl_refitP5_38_v
  rw [show 51 + 219 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, refitP5_38_v_0]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, refitP5_38_v_1]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, refitP5_38_v_2]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, refitP5_38_v_3]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, refitP5_38_v_4]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, refitP5_38_v_5]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, refitP5_38_v_6]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, refitP5_38_v_7]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, refitP5_38_v_8]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, refitP5_38_v_9]
  exact refitP5_38_v_10
private def cML_refitP5_38_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_refitP5_38_u : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684]
private theorem cMF_refitP5_38_u : cFastB 51 51 23 219 51 51 = 696 := by decide +kernel
private theorem root_refitP5_38_u : Nat.sqrt 696 = 26 := by decide +kernel
private theorem cm_refitP5_38_u : buildCMid 51 51 23 219 (nmin (168 + 1) 51) 0 = cML_refitP5_38_u := by decide +kernel
private theorem rl_refitP5_38_u : buildRInf 3 696 200 1 = rIL_refitP5_38_u := by decide +kernel
private theorem refitP5_38_u_0 : pluckerChunk 168 51 51 23 219 3 26 cML_refitP5_38_u rIL_refitP5_38_u 696 26 244 0 0 = (266042, 1551556) := by decide +kernel
private theorem refitP5_38_u_1 : pluckerChunk 168 51 51 23 219 3 26 cML_refitP5_38_u rIL_refitP5_38_u 696 26 218 266042 1551556 = (1808623, 14569944) := by decide +kernel
private theorem refitP5_38_u_2 : pluckerChunk 168 51 51 23 219 3 26 cML_refitP5_38_u rIL_refitP5_38_u 696 26 192 1808623 14569944 = (4083612, 54784303) := by decide +kernel
private theorem refitP5_38_u_3 : pluckerChunk 168 51 51 23 219 3 26 cML_refitP5_38_u rIL_refitP5_38_u 696 26 166 4083612 54784303 = (5952916, 128783592) := by decide +kernel
private theorem refitP5_38_u_4 : pluckerChunk 168 51 51 23 219 3 26 cML_refitP5_38_u rIL_refitP5_38_u 696 26 140 5952916 128783592 = (7353718, 220151960) := by decide +kernel
private theorem refitP5_38_u_5 : pluckerChunk 168 51 51 23 219 3 26 cML_refitP5_38_u rIL_refitP5_38_u 696 26 114 7353718 220151960 = (8284024, 304612960) := by decide +kernel
private theorem refitP5_38_u_6 : pluckerChunk 168 51 51 23 219 3 26 cML_refitP5_38_u rIL_refitP5_38_u 696 26 88 8284024 304612960 = (8747689, 358201437) := by decide +kernel
private theorem refitP5_38_u_7 : pluckerChunk 168 51 51 23 219 3 26 cML_refitP5_38_u rIL_refitP5_38_u 696 26 62 8747689 358201437 = (8845553, 371753638) := by decide +kernel
private theorem refitP5_38_u_8 : pluckerChunk 168 51 51 23 219 3 26 cML_refitP5_38_u rIL_refitP5_38_u 696 26 36 8845553 371753638 = (8845729, 371782343) := by decide +kernel
private theorem refitP5_38_u_9 : pluckerChunk 168 51 51 23 219 3 26 cML_refitP5_38_u rIL_refitP5_38_u 696 26 10 8845729 371782343 = (8845729, 371782343) := by decide +kernel
private theorem refitP5_38_u_10 : pluckerChunk 168 51 51 23 219 3 26 cML_refitP5_38_u rIL_refitP5_38_u 696 10 0 8845729 371782343 = (8845729, 371782343) := by decide +kernel
private theorem refitP5_38_u : pluckerUGFast 168 51 51 23 219 3 = (8845729, 371782343) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_38_u root_refitP5_38_u cm_refitP5_38_u rl_refitP5_38_u
  rw [show 51 + 219 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, refitP5_38_u_0]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, refitP5_38_u_1]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, refitP5_38_u_2]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, refitP5_38_u_3]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, refitP5_38_u_4]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, refitP5_38_u_5]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, refitP5_38_u_6]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, refitP5_38_u_7]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, refitP5_38_u_8]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, refitP5_38_u_9]
  exact refitP5_38_u_10
theorem refitP5_38_checked2601_2900 : proved 2601 2900 refitP5_38 := by
  change skewCheck 2601 2900 399 3 ⟨123,168,51,51,23,45,168⟩ = true
  exact skewCheck_of_vals refitP5_38_stats refitP5_38_rank refitP5_38_u refitP5_38_v (by decide +kernel)

def refitP5_39 : Device := ⟨⟨90,123,38,38,16,12,116⟩, 25000, 12⟩
private theorem refitP5_39_stats : triStatsFast 123 38 38 16 = (41055, 2901611, 996217) := by decide +kernel
private theorem refitP5_39_rank_0 : triRankChunk 90 38 38 16 70 54 0 = 325392 := by decide +kernel
private theorem refitP5_39_rank_1 : triRankChunk 90 38 38 16 54 0 325392 = 1077677 := by decide +kernel
private theorem refitP5_39_rank : triRankFastB 90 123 38 38 16 = 1077677 := by
  apply triRankFastB_of_chunk
  rw [show 123 + 1 = 70 + 54 by decide, triRankChunk_add, Nat.zero_add, refitP5_39_rank_0]
  exact refitP5_39_rank_1
private def cML_refitP5_39_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 271, 286, 300, 313, 325, 336, 346, 355, 363, 370, 376, 381, 385, 388, 390]
private def rIL_refitP5_39_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366]
private theorem cMF_refitP5_39_v : cFastB 38 38 16 161 38 38 = 391 := by decide +kernel
private theorem root_refitP5_39_v : Nat.sqrt 391 = 19 := by decide +kernel
private theorem cm_refitP5_39_v : buildCMid 38 38 16 161 (nmin (123 + 1) 38) 0 = cML_refitP5_39_v := by decide +kernel
private theorem rl_refitP5_39_v : buildRInf 12 391 200 1 = rIL_refitP5_39_v := by decide +kernel
private theorem refitP5_39_v_0 : pluckerChunk 123 38 38 16 161 12 19 cML_refitP5_39_v rIL_refitP5_39_v 391 26 173 0 0 = (172676, 2562832) := by decide +kernel
private theorem refitP5_39_v_1 : pluckerChunk 123 38 38 16 161 12 19 cML_refitP5_39_v rIL_refitP5_39_v 391 26 147 172676 2562832 = (930033, 18107770) := by decide +kernel
private theorem refitP5_39_v_2 : pluckerChunk 123 38 38 16 161 12 19 cML_refitP5_39_v rIL_refitP5_39_v 391 26 121 930033 18107770 = (1558544, 44834444) := by decide +kernel
private theorem refitP5_39_v_3 : pluckerChunk 123 38 38 16 161 12 19 cML_refitP5_39_v rIL_refitP5_39_v 391 26 95 1558544 44834444 = (1922739, 69618294) := by decide +kernel
private theorem refitP5_39_v_4 : pluckerChunk 123 38 38 16 161 12 19 cML_refitP5_39_v rIL_refitP5_39_v 391 26 69 1922739 69618294 = (2030693, 79530822) := by decide +kernel
private theorem refitP5_39_v_5 : pluckerChunk 123 38 38 16 161 12 19 cML_refitP5_39_v rIL_refitP5_39_v 391 26 43 2030693 79530822 = (2031544, 79628711) := by decide +kernel
private theorem refitP5_39_v_6 : pluckerChunk 123 38 38 16 161 12 19 cML_refitP5_39_v rIL_refitP5_39_v 391 26 17 2031544 79628711 = (2031544, 79628711) := by decide +kernel
private theorem refitP5_39_v_7 : pluckerChunk 123 38 38 16 161 12 19 cML_refitP5_39_v rIL_refitP5_39_v 391 17 0 2031544 79628711 = (2031544, 79628711) := by decide +kernel
private theorem refitP5_39_v : pluckerUGFast 123 38 38 16 161 12 = (2031544, 79628711) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_39_v root_refitP5_39_v cm_refitP5_39_v rl_refitP5_39_v
  rw [show 38 + 161 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, refitP5_39_v_0]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, refitP5_39_v_1]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, refitP5_39_v_2]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, refitP5_39_v_3]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, refitP5_39_v_4]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, refitP5_39_v_5]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, refitP5_39_v_6]
  exact refitP5_39_v_7
theorem refitP5_39_checked2601_2900 : proved 2601 2900 refitP5_39 := by
  change skewCheck 2601 2900 25000 12 ⟨90,123,38,38,16,12,116⟩ = true
  exact skewCheck_of_vals refitP5_39_stats refitP5_39_rank refitP5_39_v refitP5_39_v (by decide +kernel)

def refitP5_40 : Device := ⟨⟨69,94,30,30,13,7,84⟩, 93, 0⟩
private theorem refitP5_40_stats : triStatsFast 94 30 30 13 = (20160, 1093281, 386162) := by decide +kernel
private theorem refitP5_40_rank_0 : triRankChunk 69 30 30 13 70 25 0 = 274715 := by decide +kernel
private theorem refitP5_40_rank_1 : triRankChunk 69 30 30 13 25 0 274715 = 406399 := by decide +kernel
private theorem refitP5_40_rank : triRankFastB 69 94 30 30 13 = 406399 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, refitP5_40_rank_0]
  exact refitP5_40_rank_1
private def cML_refitP5_40_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_refitP5_40_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240]
private theorem cMF_refitP5_40_v : cFastB 30 30 13 124 30 30 = 252 := by decide +kernel
private theorem root_refitP5_40_v : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_refitP5_40_v : buildCMid 30 30 13 124 (nmin (94 + 1) 30) 0 = cML_refitP5_40_v := by decide +kernel
private theorem rl_refitP5_40_v : buildRInf 7 252 200 1 = rIL_refitP5_40_v := by decide +kernel
private theorem refitP5_40_v_0 : pluckerChunk 94 30 30 13 124 7 15 cML_refitP5_40_v rIL_refitP5_40_v 252 26 128 0 0 = (131180, 1292220) := by decide +kernel
private theorem refitP5_40_v_1 : pluckerChunk 94 30 30 13 124 7 15 cML_refitP5_40_v rIL_refitP5_40_v 252 26 102 131180 1292220 = (520568, 8626225) := by decide +kernel
private theorem refitP5_40_v_2 : pluckerChunk 94 30 30 13 124 7 15 cML_refitP5_40_v rIL_refitP5_40_v 252 26 76 520568 8626225 = (752774, 18651747) := by decide +kernel
private theorem refitP5_40_v_3 : pluckerChunk 94 30 30 13 124 7 15 cML_refitP5_40_v rIL_refitP5_40_v 252 26 50 752774 18651747 = (819518, 23079048) := by decide +kernel
private theorem refitP5_40_v_4 : pluckerChunk 94 30 30 13 124 7 15 cML_refitP5_40_v rIL_refitP5_40_v 252 26 24 819518 23079048 = (819814, 23105195) := by decide +kernel
private theorem refitP5_40_v_5 : pluckerChunk 94 30 30 13 124 7 15 cML_refitP5_40_v rIL_refitP5_40_v 252 24 0 819814 23105195 = (819814, 23105195) := by decide +kernel
private theorem refitP5_40_v : pluckerUGFast 94 30 30 13 124 7 = (819814, 23105195) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_40_v root_refitP5_40_v cm_refitP5_40_v rl_refitP5_40_v
  rw [show 30 + 124 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, refitP5_40_v_0]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, refitP5_40_v_1]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, refitP5_40_v_2]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, refitP5_40_v_3]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, refitP5_40_v_4]
  exact refitP5_40_v_5
private def cML_refitP5_40_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_refitP5_40_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240]
private theorem cMF_refitP5_40_u : cFastB 30 30 13 124 30 30 = 252 := by decide +kernel
private theorem root_refitP5_40_u : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_refitP5_40_u : buildCMid 30 30 13 124 (nmin (94 + 1) 30) 0 = cML_refitP5_40_u := by decide +kernel
private theorem rl_refitP5_40_u : buildRInf 0 252 200 1 = rIL_refitP5_40_u := by decide +kernel
private theorem refitP5_40_u_0 : pluckerChunk 94 30 30 13 124 0 15 cML_refitP5_40_u rIL_refitP5_40_u 252 26 128 0 0 = (143283, 408015) := by decide +kernel
private theorem refitP5_40_u_1 : pluckerChunk 94 30 30 13 124 0 15 cML_refitP5_40_u rIL_refitP5_40_u 252 26 102 143283 408015 = (598961, 4458475) := by decide +kernel
private theorem refitP5_40_u_2 : pluckerChunk 94 30 30 13 124 0 15 cML_refitP5_40_u rIL_refitP5_40_u 252 26 76 598961 4458475 = (921075, 13984475) := by decide +kernel
private theorem refitP5_40_u_3 : pluckerChunk 94 30 30 13 124 0 15 cML_refitP5_40_u rIL_refitP5_40_u 252 26 50 921075 13984475 = (1073262, 22224111) := by decide +kernel
private theorem refitP5_40_u_4 : pluckerChunk 94 30 30 13 124 0 15 cML_refitP5_40_u rIL_refitP5_40_u 252 26 24 1073262 22224111 = (1093047, 23704220) := by decide +kernel
private theorem refitP5_40_u_5 : pluckerChunk 94 30 30 13 124 0 15 cML_refitP5_40_u rIL_refitP5_40_u 252 24 0 1093047 23704220 = (1093047, 23704220) := by decide +kernel
private theorem refitP5_40_u : pluckerUGFast 94 30 30 13 124 0 = (1093047, 23704220) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_40_u root_refitP5_40_u cm_refitP5_40_u rl_refitP5_40_u
  rw [show 30 + 124 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, refitP5_40_u_0]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, refitP5_40_u_1]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, refitP5_40_u_2]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, refitP5_40_u_3]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, refitP5_40_u_4]
  exact refitP5_40_u_5
theorem refitP5_40_checked2601_2900 : proved 2601 2900 refitP5_40 := by
  change skewCheck 2601 2900 93 0 ⟨69,94,30,30,13,7,84⟩ = true
  exact skewCheck_of_vals refitP5_40_stats refitP5_40_rank refitP5_40_u refitP5_40_v (by decide +kernel)

def refitP5_41 : Device := ⟨⟨49,67,21,21,9,3,73⟩, 99, 0⟩
private theorem refitP5_41_stats : triStatsFast 67 21 21 9 = (7475, 288210, 99745) := by decide +kernel
private theorem refitP5_41_rank_0 : triRankChunk 49 21 21 9 68 0 0 = 107396 := by decide +kernel
private theorem refitP5_41_rank : triRankFastB 49 67 21 21 9 = 107396 := by
  apply triRankFastB_of_chunk
  exact refitP5_41_rank_0
private def cML_refitP5_41_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_refitP5_41_v : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126]
private theorem cMF_refitP5_41_v : cFastB 21 21 9 88 21 21 = 130 := by decide +kernel
private theorem root_refitP5_41_v : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_refitP5_41_v : buildCMid 21 21 9 88 (nmin (67 + 1) 21) 0 = cML_refitP5_41_v := by decide +kernel
private theorem rl_refitP5_41_v : buildRInf 3 130 200 1 = rIL_refitP5_41_v := by decide +kernel
private theorem refitP5_41_v_0 : pluckerChunk 67 21 21 9 88 3 11 cML_refitP5_41_v rIL_refitP5_41_v 130 26 83 0 0 = (84574, 531766) := by decide +kernel
private theorem refitP5_41_v_1 : pluckerChunk 67 21 21 9 88 3 11 cML_refitP5_41_v rIL_refitP5_41_v 130 26 57 84574 531766 = (204977, 2985295) := by decide +kernel
private theorem refitP5_41_v_2 : pluckerChunk 67 21 21 9 88 3 11 cML_refitP5_41_v rIL_refitP5_41_v 130 26 31 204977 2985295 = (239617, 4474447) := by decide +kernel
private theorem refitP5_41_v_3 : pluckerChunk 67 21 21 9 88 3 11 cML_refitP5_41_v rIL_refitP5_41_v 130 26 5 239617 4474447 = (239688, 4478963) := by decide +kernel
private theorem refitP5_41_v_4 : pluckerChunk 67 21 21 9 88 3 11 cML_refitP5_41_v rIL_refitP5_41_v 130 5 0 239688 4478963 = (239688, 4478963) := by decide +kernel
private theorem refitP5_41_v : pluckerUGFast 67 21 21 9 88 3 = (239688, 4478963) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_41_v root_refitP5_41_v cm_refitP5_41_v rl_refitP5_41_v
  rw [show 21 + 88 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, refitP5_41_v_0]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, refitP5_41_v_1]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, refitP5_41_v_2]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, refitP5_41_v_3]
  exact refitP5_41_v_4
private def cML_refitP5_41_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_refitP5_41_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_refitP5_41_u : cFastB 21 21 9 88 21 21 = 130 := by decide +kernel
private theorem root_refitP5_41_u : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_refitP5_41_u : buildCMid 21 21 9 88 (nmin (67 + 1) 21) 0 = cML_refitP5_41_u := by decide +kernel
private theorem rl_refitP5_41_u : buildRInf 0 130 200 1 = rIL_refitP5_41_u := by decide +kernel
private theorem refitP5_41_u_0 : pluckerChunk 67 21 21 9 88 0 11 cML_refitP5_41_u rIL_refitP5_41_u 130 26 83 0 0 = (89740, 275684) := by decide +kernel
private theorem refitP5_41_u_1 : pluckerChunk 67 21 21 9 88 0 11 cML_refitP5_41_u rIL_refitP5_41_u 130 26 57 89740 275684 = (230790, 2333980) := by decide +kernel
private theorem refitP5_41_u_2 : pluckerChunk 67 21 21 9 88 0 11 cML_refitP5_41_u rIL_refitP5_41_u 130 26 31 230790 2333980 = (286044, 4418325) := by decide +kernel
private theorem refitP5_41_u_3 : pluckerChunk 67 21 21 9 88 0 11 cML_refitP5_41_u rIL_refitP5_41_u 130 26 5 286044 4418325 = (288154, 4538393) := by decide +kernel
private theorem refitP5_41_u_4 : pluckerChunk 67 21 21 9 88 0 11 cML_refitP5_41_u rIL_refitP5_41_u 130 5 0 288154 4538393 = (288154, 4538393) := by decide +kernel
private theorem refitP5_41_u : pluckerUGFast 67 21 21 9 88 0 = (288154, 4538393) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_41_u root_refitP5_41_u cm_refitP5_41_u rl_refitP5_41_u
  rw [show 21 + 88 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, refitP5_41_u_0]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, refitP5_41_u_1]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, refitP5_41_u_2]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, refitP5_41_u_3]
  exact refitP5_41_u_4
theorem refitP5_41_checked2601_2900 : proved 2601 2900 refitP5_41 := by
  change skewCheck 2601 2900 99 0 ⟨49,67,21,21,9,3,73⟩ = true
  exact skewCheck_of_vals refitP5_41_stats refitP5_41_rank refitP5_41_u refitP5_41_v (by decide +kernel)

def refitP5_42 : Device := ⟨⟨41,56,17,17,8,1,80⟩, 79, 0⟩
private theorem refitP5_42_stats : triStatsFast 56 17 17 8 = (4365, 140100, 47400) := by decide +kernel
private theorem refitP5_42_rank_0 : triRankChunk 41 17 17 8 57 0 0 = 53009 := by decide +kernel
private theorem refitP5_42_rank : triRankFastB 41 56 17 17 8 = 53009 := by
  apply triRankFastB_of_chunk
  exact refitP5_42_rank_0
private def cML_refitP5_42_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 62, 69, 75, 80, 84, 87, 89]
private def rIL_refitP5_42_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_refitP5_42_v : cFastB 17 17 8 73 17 17 = 90 := by decide +kernel
private theorem root_refitP5_42_v : Nat.sqrt 90 = 9 := by decide +kernel
private theorem cm_refitP5_42_v : buildCMid 17 17 8 73 (nmin (56 + 1) 17) 0 = cML_refitP5_42_v := by decide +kernel
private theorem rl_refitP5_42_v : buildRInf 1 90 200 1 = rIL_refitP5_42_v := by decide +kernel
private theorem refitP5_42_v_0 : pluckerChunk 56 17 17 8 73 1 9 cML_refitP5_42_v rIL_refitP5_42_v 90 26 64 0 0 = (59500, 287771) := by decide +kernel
private theorem refitP5_42_v_1 : pluckerChunk 56 17 17 8 73 1 9 cML_refitP5_42_v rIL_refitP5_42_v 90 26 38 59500 287771 = (120843, 1521065) := by decide +kernel
private theorem refitP5_42_v_2 : pluckerChunk 56 17 17 8 73 1 9 cML_refitP5_42_v rIL_refitP5_42_v 90 26 12 120843 1521065 = (129503, 1869911) := by decide +kernel
private theorem refitP5_42_v_3 : pluckerChunk 56 17 17 8 73 1 9 cML_refitP5_42_v rIL_refitP5_42_v 90 12 0 129503 1869911 = (129503, 1869911) := by decide +kernel
private theorem refitP5_42_v : pluckerUGFast 56 17 17 8 73 1 = (129503, 1869911) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_42_v root_refitP5_42_v cm_refitP5_42_v rl_refitP5_42_v
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, refitP5_42_v_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, refitP5_42_v_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, refitP5_42_v_2]
  exact refitP5_42_v_3
private def cML_refitP5_42_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 62, 69, 75, 80, 84, 87, 89]
private def rIL_refitP5_42_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_refitP5_42_u : cFastB 17 17 8 73 17 17 = 90 := by decide +kernel
private theorem root_refitP5_42_u : Nat.sqrt 90 = 9 := by decide +kernel
private theorem cm_refitP5_42_u : buildCMid 17 17 8 73 (nmin (56 + 1) 17) 0 = cML_refitP5_42_u := by decide +kernel
private theorem rl_refitP5_42_u : buildRInf 0 90 200 1 = rIL_refitP5_42_u := by decide +kernel
private theorem refitP5_42_u_0 : pluckerChunk 56 17 17 8 73 0 9 cML_refitP5_42_u rIL_refitP5_42_u 90 26 64 0 0 = (61225, 219503) := by decide +kernel
private theorem refitP5_42_u_1 : pluckerChunk 56 17 17 8 73 0 9 cML_refitP5_42_u rIL_refitP5_42_u 90 26 38 61225 219503 = (128175, 1416832) := by decide +kernel
private theorem refitP5_42_u_2 : pluckerChunk 56 17 17 8 73 0 9 cML_refitP5_42_u rIL_refitP5_42_u 90 26 12 128175 1416832 = (140100, 1876333) := by decide +kernel
private theorem refitP5_42_u_3 : pluckerChunk 56 17 17 8 73 0 9 cML_refitP5_42_u rIL_refitP5_42_u 90 12 0 140100 1876333 = (140100, 1876333) := by decide +kernel
private theorem refitP5_42_u : pluckerUGFast 56 17 17 8 73 0 = (140100, 1876333) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_42_u root_refitP5_42_u cm_refitP5_42_u rl_refitP5_42_u
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, refitP5_42_u_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, refitP5_42_u_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, refitP5_42_u_2]
  exact refitP5_42_u_3
theorem refitP5_42_checked2601_2900 : proved 2601 2900 refitP5_42 := by
  change skewCheck 2601 2900 79 0 ⟨41,56,17,17,8,1,80⟩ = true
  exact skewCheck_of_vals refitP5_42_stats refitP5_42_rank refitP5_42_u refitP5_42_v (by decide +kernel)


end Koala7039.Projection.Cases
