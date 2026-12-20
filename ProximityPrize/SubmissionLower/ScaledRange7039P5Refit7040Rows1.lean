import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP5_1 : Device := ⟨⟨95,130,37,37,14,25,420⟩, 8500000, 12⟩
private theorem refitP5_1_stats : triStatsFast 130 37 37 14 = (40500, 2995140, 945780) := by decide +kernel
private theorem refitP5_1_rank_0 : triRankChunk 95 37 37 14 70 61 0 = 271375 := by decide +kernel
private theorem refitP5_1_rank_1 : triRankChunk 95 37 37 14 61 0 271375 = 1136339 := by decide +kernel
private theorem refitP5_1_rank : triRankFastB 95 130 37 37 14 = 1136339 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 70 + 61 by decide, triRankChunk_add, Nat.zero_add, refitP5_1_rank_0]
  exact refitP5_1_rank_1
private def cML_refitP5_1_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 269, 282, 294, 305, 315, 324, 332, 339, 345, 350, 354, 357, 359]
private def rIL_refitP5_1_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331]
private theorem cMF_refitP5_1_v : cFastB 37 37 14 167 37 37 = 360 := by decide +kernel
private theorem root_refitP5_1_v : Nat.sqrt 360 = 18 := by decide +kernel
private theorem cm_refitP5_1_v : buildCMid 37 37 14 167 (nmin (130 + 1) 37) 0 = cML_refitP5_1_v := by decide +kernel
private theorem rl_refitP5_1_v : buildRInf 25 360 200 1 = rIL_refitP5_1_v := by decide +kernel
private theorem refitP5_1_v_0 : pluckerChunk 130 37 37 14 167 25 18 cML_refitP5_1_v rIL_refitP5_1_v 360 26 178 0 0 = (162302, 4519080) := by decide +kernel
private theorem refitP5_1_v_1 : pluckerChunk 130 37 37 14 167 25 18 cML_refitP5_1_v rIL_refitP5_1_v 360 26 152 162302 4519080 = (822876, 27220718) := by decide +kernel
private theorem refitP5_1_v_2 : pluckerChunk 130 37 37 14 167 25 18 cML_refitP5_1_v rIL_refitP5_1_v 360 26 126 822876 27220718 = (1333880, 56469496) := by decide +kernel
private theorem refitP5_1_v_3 : pluckerChunk 130 37 37 14 167 25 18 cML_refitP5_1_v rIL_refitP5_1_v 360 26 100 1333880 56469496 = (1601524, 78585116) := by decide +kernel
private theorem refitP5_1_v_4 : pluckerChunk 130 37 37 14 167 25 18 cML_refitP5_1_v rIL_refitP5_1_v 360 26 74 1601524 78585116 = (1650067, 83691673) := by decide +kernel
private theorem refitP5_1_v_5 : pluckerChunk 130 37 37 14 167 25 18 cML_refitP5_1_v rIL_refitP5_1_v 360 26 48 1650067 83691673 = (1650067, 83691673) := by decide +kernel
private theorem refitP5_1_v_6 : pluckerChunk 130 37 37 14 167 25 18 cML_refitP5_1_v rIL_refitP5_1_v 360 26 22 1650067 83691673 = (1650067, 83691673) := by decide +kernel
private theorem refitP5_1_v_7 : pluckerChunk 130 37 37 14 167 25 18 cML_refitP5_1_v rIL_refitP5_1_v 360 22 0 1650067 83691673 = (1650067, 83691673) := by decide +kernel
private theorem refitP5_1_v : pluckerUGFast 130 37 37 14 167 25 = (1650067, 83691673) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_1_v root_refitP5_1_v cm_refitP5_1_v rl_refitP5_1_v
  rw [show 37 + 167 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, refitP5_1_v_0]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, refitP5_1_v_1]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, refitP5_1_v_2]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, refitP5_1_v_3]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, refitP5_1_v_4]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, refitP5_1_v_5]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, refitP5_1_v_6]
  exact refitP5_1_v_7
private def cML_refitP5_1_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 269, 282, 294, 305, 315, 324, 332, 339, 345, 350, 354, 357, 359]
private def rIL_refitP5_1_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342]
private theorem cMF_refitP5_1_u : cFastB 37 37 14 167 37 37 = 360 := by decide +kernel
private theorem root_refitP5_1_u : Nat.sqrt 360 = 18 := by decide +kernel
private theorem cm_refitP5_1_u : buildCMid 37 37 14 167 (nmin (130 + 1) 37) 0 = cML_refitP5_1_u := by decide +kernel
private theorem rl_refitP5_1_u : buildRInf 12 360 200 1 = rIL_refitP5_1_u := by decide +kernel
private theorem refitP5_1_u_0 : pluckerChunk 130 37 37 14 167 12 18 cML_refitP5_1_u rIL_refitP5_1_u 360 26 178 0 0 = (184779, 2742123) := by decide +kernel
private theorem refitP5_1_u_1 : pluckerChunk 130 37 37 14 167 12 18 cML_refitP5_1_u rIL_refitP5_1_u 360 26 152 184779 2742123 = (956280, 19062360) := by decide +kernel
private theorem refitP5_1_u_2 : pluckerChunk 130 37 37 14 167 12 18 cML_refitP5_1_u rIL_refitP5_1_u 360 26 126 956280 19062360 = (1593644, 46999022) := by decide +kernel
private theorem refitP5_1_u_3 : pluckerChunk 130 37 37 14 167 12 18 cML_refitP5_1_u rIL_refitP5_1_u 360 26 100 1593644 46999022 = (1987648, 74373252) := by decide +kernel
private theorem refitP5_1_u_4 : pluckerChunk 130 37 37 14 167 12 18 cML_refitP5_1_u rIL_refitP5_1_u 360 26 74 1987648 74373252 = (2139588, 88661631) := by decide +kernel
private theorem refitP5_1_u_5 : pluckerChunk 130 37 37 14 167 12 18 cML_refitP5_1_u rIL_refitP5_1_u 360 26 48 2139588 88661631 = (2145761, 89378004) := by decide +kernel
private theorem refitP5_1_u_6 : pluckerChunk 130 37 37 14 167 12 18 cML_refitP5_1_u rIL_refitP5_1_u 360 26 22 2145761 89378004 = (2145761, 89378004) := by decide +kernel
private theorem refitP5_1_u_7 : pluckerChunk 130 37 37 14 167 12 18 cML_refitP5_1_u rIL_refitP5_1_u 360 22 0 2145761 89378004 = (2145761, 89378004) := by decide +kernel
private theorem refitP5_1_u : pluckerUGFast 130 37 37 14 167 12 = (2145761, 89378004) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_1_u root_refitP5_1_u cm_refitP5_1_u rl_refitP5_1_u
  rw [show 37 + 167 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, refitP5_1_u_0]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, refitP5_1_u_1]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, refitP5_1_u_2]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, refitP5_1_u_3]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, refitP5_1_u_4]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, refitP5_1_u_5]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, refitP5_1_u_6]
  exact refitP5_1_u_7
theorem refitP5_1_checked2601_2900 : proved 2601 2900 refitP5_1 := by
  change skewCheck 2601 2900 8500000 12 ⟨95,130,37,37,14,25,420⟩ = true
  exact skewCheck_of_vals refitP5_1_stats refitP5_1_rank refitP5_1_u refitP5_1_v (by decide +kernel)

def refitP5_2 : Device := ⟨⟨174,239,68,64,25,64,716⟩, 20000000, 25⟩
private theorem refitP5_2_stats : triStatsFast 239 68 64 25 = (233924, 31778381, 9990431) := by decide +kernel
private theorem refitP5_2_rank_0 : triRankChunk 174 68 64 25 70 170 0 = 361249 := by decide +kernel
private theorem refitP5_2_rank_1 : triRankChunk 174 68 64 25 70 100 361249 = 3723110 := by decide +kernel
private theorem refitP5_2_rank_2 : triRankChunk 174 68 64 25 70 30 3723110 = 11180840 := by decide +kernel
private theorem refitP5_2_rank_3 : triRankChunk 174 68 64 25 30 0 11180840 = 11933085 := by decide +kernel
private theorem refitP5_2_rank : triRankFastB 174 239 68 64 25 = 11933085 := by
  apply triRankFastB_of_chunk
  rw [show 239 + 1 = 70 + 170 by decide, triRankChunk_add, Nat.zero_add, refitP5_2_rank_0]
  rw [show 170 = 70 + 100 by decide, triRankChunk_add, Nat.zero_add, refitP5_2_rank_1]
  rw [show 100 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, refitP5_2_rank_2]
  exact refitP5_2_rank_3
private def cML_refitP5_2_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 611, 637, 663, 689, 715, 741, 767, 793, 819, 844, 868, 891, 913, 934, 954, 973, 991, 1008, 1024, 1039, 1053, 1066, 1078, 1089, 1099, 1108, 1116, 1123, 1129]
private def rIL_refitP5_2_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem cMF_refitP5_2_v : cFastB 68 64 25 307 64 68 = 1134 := by decide +kernel
private theorem root_refitP5_2_v : Nat.sqrt 1134 = 33 := by decide +kernel
private theorem cm_refitP5_2_v : buildCMid 68 64 25 307 (nmin (239 + 1) 64) 0 = cML_refitP5_2_v := by decide +kernel
private theorem rl_refitP5_2_v : buildRInf 64 1134 200 1 = rIL_refitP5_2_v := by decide +kernel
private theorem refitP5_2_v_0 : pluckerChunk 239 68 64 25 307 64 33 cML_refitP5_2_v rIL_refitP5_2_v 1134 26 349 0 0 = (283332, 18935328) := by decide +kernel
private theorem refitP5_2_v_1 : pluckerChunk 239 68 64 25 307 64 33 cML_refitP5_2_v rIL_refitP5_2_v 1134 26 323 283332 18935328 = (1938024, 133806363) := by decide +kernel
private theorem refitP5_2_v_2 : pluckerChunk 239 68 64 25 307 64 33 cML_refitP5_2_v rIL_refitP5_2_v 1134 26 297 1938024 133806363 = (5426624, 395236126) := by decide +kernel
private theorem refitP5_2_v_3 : pluckerChunk 239 68 64 25 307 64 33 cML_refitP5_2_v rIL_refitP5_2_v 1134 26 271 5426624 395236126 = (8667420, 707735976) := by decide +kernel
private theorem refitP5_2_v_4 : pluckerChunk 239 68 64 25 307 64 33 cML_refitP5_2_v rIL_refitP5_2_v 1134 26 245 8667420 707735976 = (11141632, 1010693410) := by decide +kernel
private theorem refitP5_2_v_5 : pluckerChunk 239 68 64 25 307 64 33 cML_refitP5_2_v rIL_refitP5_2_v 1134 26 219 11141632 1010693410 = (12849260, 1264246060) := by decide +kernel
private theorem refitP5_2_v_6 : pluckerChunk 239 68 64 25 307 64 33 cML_refitP5_2_v rIL_refitP5_2_v 1134 26 193 12849260 1264246060 = (13790454, 1428553865) := by decide +kernel
private theorem refitP5_2_v_7 : pluckerChunk 239 68 64 25 307 64 33 cML_refitP5_2_v rIL_refitP5_2_v 1134 26 167 13790454 1428553865 = (14038884, 1478380185) := by decide +kernel
private theorem refitP5_2_v_8 : pluckerChunk 239 68 64 25 307 64 33 cML_refitP5_2_v rIL_refitP5_2_v 1134 26 141 14038884 1478380185 = (14040750, 1478806563) := by decide +kernel
private theorem refitP5_2_v_9 : pluckerChunk 239 68 64 25 307 64 33 cML_refitP5_2_v rIL_refitP5_2_v 1134 26 115 14040750 1478806563 = (14040750, 1478806563) := by decide +kernel
private theorem refitP5_2_v_10 : pluckerChunk 239 68 64 25 307 64 33 cML_refitP5_2_v rIL_refitP5_2_v 1134 26 89 14040750 1478806563 = (14040750, 1478806563) := by decide +kernel
private theorem refitP5_2_v_11 : pluckerChunk 239 68 64 25 307 64 33 cML_refitP5_2_v rIL_refitP5_2_v 1134 26 63 14040750 1478806563 = (14040750, 1478806563) := by decide +kernel
private theorem refitP5_2_v_12 : pluckerChunk 239 68 64 25 307 64 33 cML_refitP5_2_v rIL_refitP5_2_v 1134 26 37 14040750 1478806563 = (14040750, 1478806563) := by decide +kernel
private theorem refitP5_2_v_13 : pluckerChunk 239 68 64 25 307 64 33 cML_refitP5_2_v rIL_refitP5_2_v 1134 26 11 14040750 1478806563 = (14040750, 1478806563) := by decide +kernel
private theorem refitP5_2_v_14 : pluckerChunk 239 68 64 25 307 64 33 cML_refitP5_2_v rIL_refitP5_2_v 1134 11 0 14040750 1478806563 = (14040750, 1478806563) := by decide +kernel
private theorem refitP5_2_v : pluckerUGFast 239 68 64 25 307 64 = (14040750, 1478806563) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_2_v root_refitP5_2_v cm_refitP5_2_v rl_refitP5_2_v
  rw [show 68 + 307 = 26 + 349 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_v_0]
  rw [show 349 = 26 + 323 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_v_1]
  rw [show 323 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_v_2]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_v_3]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_v_4]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_v_5]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_v_6]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_v_7]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_v_8]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_v_9]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_v_10]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_v_11]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_v_12]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_v_13]
  exact refitP5_2_v_14
private def cML_refitP5_2_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 611, 637, 663, 689, 715, 741, 767, 793, 819, 844, 868, 891, 913, 934, 954, 973, 991, 1008, 1024, 1039, 1053, 1066, 1078, 1089, 1099, 1108, 1116, 1123, 1129]
private def rIL_refitP5_2_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747, 789, 831, 874, 917, 961, 1005, 1050, 1095]
private theorem cMF_refitP5_2_u : cFastB 68 64 25 307 64 68 = 1134 := by decide +kernel
private theorem root_refitP5_2_u : Nat.sqrt 1134 = 33 := by decide +kernel
private theorem cm_refitP5_2_u : buildCMid 68 64 25 307 (nmin (239 + 1) 64) 0 = cML_refitP5_2_u := by decide +kernel
private theorem rl_refitP5_2_u : buildRInf 25 1134 200 1 = rIL_refitP5_2_u := by decide +kernel
private theorem refitP5_2_u_0 : pluckerChunk 239 68 64 25 307 25 33 cML_refitP5_2_u rIL_refitP5_2_u 1134 26 349 0 0 = (350763, 9760890) := by decide +kernel
private theorem refitP5_2_u_1 : pluckerChunk 239 68 64 25 307 25 33 cML_refitP5_2_u rIL_refitP5_2_u 1134 26 323 350763 9760890 = (2435391, 73129344) := by decide +kernel
private theorem refitP5_2_u_2 : pluckerChunk 239 68 64 25 307 25 33 cML_refitP5_2_u rIL_refitP5_2_u 1134 26 297 2435391 73129344 = (6945541, 234328450) := by decide +kernel
private theorem refitP5_2_u_3 : pluckerChunk 239 68 64 25 307 25 33 cML_refitP5_2_u rIL_refitP5_2_u 1134 26 271 6945541 234328450 = (11348875, 485104950) := by decide +kernel
private theorem refitP5_2_u_4 : pluckerChunk 239 68 64 25 307 25 33 cML_refitP5_2_u rIL_refitP5_2_u 1134 26 245 11348875 485104950 = (14985625, 786791010) := by decide +kernel
private theorem refitP5_2_u_5 : pluckerChunk 239 68 64 25 307 25 33 cML_refitP5_2_u rIL_refitP5_2_u 1134 26 219 14985625 786791010 = (17855791, 1099524262) := by decide +kernel
private theorem refitP5_2_u_6 : pluckerChunk 239 68 64 25 307 25 33 cML_refitP5_2_u rIL_refitP5_2_u 1134 26 193 17855791 1099524262 = (19959373, 1383442338) := by decide +kernel
private theorem refitP5_2_u_7 : pluckerChunk 239 68 64 25 307 25 33 cML_refitP5_2_u rIL_refitP5_2_u 1134 26 167 19959373 1383442338 = (21296371, 1598682870) := by decide +kernel
private theorem refitP5_2_u_8 : pluckerChunk 239 68 64 25 307 25 33 cML_refitP5_2_u rIL_refitP5_2_u 1134 26 141 21296371 1598682870 = (21876785, 1707233811) := by decide +kernel
private theorem refitP5_2_u_9 : pluckerChunk 239 68 64 25 307 25 33 cML_refitP5_2_u rIL_refitP5_2_u 1134 26 115 21876785 1707233811 = (21942105, 1721096696) := by decide +kernel
private theorem refitP5_2_u_10 : pluckerChunk 239 68 64 25 307 25 33 cML_refitP5_2_u rIL_refitP5_2_u 1134 26 89 21942105 1721096696 = (21942105, 1721096696) := by decide +kernel
private theorem refitP5_2_u_11 : pluckerChunk 239 68 64 25 307 25 33 cML_refitP5_2_u rIL_refitP5_2_u 1134 26 63 21942105 1721096696 = (21942105, 1721096696) := by decide +kernel
private theorem refitP5_2_u_12 : pluckerChunk 239 68 64 25 307 25 33 cML_refitP5_2_u rIL_refitP5_2_u 1134 26 37 21942105 1721096696 = (21942105, 1721096696) := by decide +kernel
private theorem refitP5_2_u_13 : pluckerChunk 239 68 64 25 307 25 33 cML_refitP5_2_u rIL_refitP5_2_u 1134 26 11 21942105 1721096696 = (21942105, 1721096696) := by decide +kernel
private theorem refitP5_2_u_14 : pluckerChunk 239 68 64 25 307 25 33 cML_refitP5_2_u rIL_refitP5_2_u 1134 11 0 21942105 1721096696 = (21942105, 1721096696) := by decide +kernel
private theorem refitP5_2_u : pluckerUGFast 239 68 64 25 307 25 = (21942105, 1721096696) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_2_u root_refitP5_2_u cm_refitP5_2_u rl_refitP5_2_u
  rw [show 68 + 307 = 26 + 349 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_u_0]
  rw [show 349 = 26 + 323 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_u_1]
  rw [show 323 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_u_2]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_u_3]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_u_4]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_u_5]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_u_6]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_u_7]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_u_8]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_u_9]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_u_10]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_u_11]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_u_12]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, refitP5_2_u_13]
  exact refitP5_2_u_14
theorem refitP5_2_checked2601_2900 : proved 2601 2900 refitP5_2 := by
  change skewCheck 2601 2900 20000000 25 ⟨174,239,68,64,25,64,716⟩ = true
  exact skewCheck_of_vals refitP5_2_stats refitP5_2_rank refitP5_2_u refitP5_2_v (by decide +kernel)

def refitP5_3 : Device := ⟨⟨146,199,62,62,27,32,164⟩, 25000, 20⟩
private theorem refitP5_3_stats : triStatsFast 199 62 62 27 = (170352, 19503204, 6788586) := by decide +kernel
private theorem refitP5_3_rank_0 : triRankChunk 146 62 62 27 70 130 0 = 497406 := by decide +kernel
private theorem refitP5_3_rank_1 : triRankChunk 146 62 62 27 70 60 497406 = 4199918 := by decide +kernel
private theorem refitP5_3_rank_2 : triRankChunk 146 62 62 27 60 0 4199918 = 7239969 := by decide +kernel
private theorem refitP5_3_rank : triRankFastB 146 199 62 62 27 = 7239969 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 70 + 130 by decide, triRankChunk_add, Nat.zero_add, refitP5_3_rank_0]
  rw [show 130 = 70 + 60 by decide, triRankChunk_add, Nat.zero_add, refitP5_3_rank_1]
  exact refitP5_3_rank_2
private def cML_refitP5_3_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 657, 683, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005, 1007]
private def rIL_refitP5_3_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 866, 916, 966]
private theorem cMF_refitP5_3_v : cFastB 62 62 27 261 62 62 = 1008 := by decide +kernel
private theorem root_refitP5_3_v : Nat.sqrt 1008 = 31 := by decide +kernel
private theorem cm_refitP5_3_v : buildCMid 62 62 27 261 (nmin (199 + 1) 62) 0 = cML_refitP5_3_v := by decide +kernel
private theorem rl_refitP5_3_v : buildRInf 32 1008 200 1 = rIL_refitP5_3_v := by decide +kernel
private theorem refitP5_3_v_0 : pluckerChunk 199 62 62 27 261 32 31 cML_refitP5_3_v rIL_refitP5_3_v 1008 26 297 0 0 = (269500, 9387160) := by decide +kernel
private theorem refitP5_3_v_1 : pluckerChunk 199 62 62 27 261 32 31 cML_refitP5_3_v rIL_refitP5_3_v 1008 26 271 269500 9387160 = (1836000, 68017803) := by decide +kernel
private theorem refitP5_3_v_2 : pluckerChunk 199 62 62 27 261 32 31 cML_refitP5_3_v rIL_refitP5_3_v 1008 26 245 1836000 68017803 = (4927025, 206128273) := by decide +kernel
private theorem refitP5_3_v_3 : pluckerChunk 199 62 62 27 261 32 31 cML_refitP5_3_v rIL_refitP5_3_v 1008 26 219 4927025 206128273 = (7559551, 386405409) := by decide +kernel
private theorem refitP5_3_v_4 : pluckerChunk 199 62 62 27 261 32 31 cML_refitP5_3_v rIL_refitP5_3_v 1008 26 193 7559551 386405409 = (9510669, 570699337) := by decide +kernel
private theorem refitP5_3_v_5 : pluckerChunk 199 62 62 27 261 32 31 cML_refitP5_3_v rIL_refitP5_3_v 1008 26 167 9510669 570699337 = (10780379, 723576841) := by decide +kernel
private theorem refitP5_3_v_6 : pluckerChunk 199 62 62 27 261 32 31 cML_refitP5_3_v rIL_refitP5_3_v 1008 26 141 10780379 723576841 = (11371845, 810057213) := by decide +kernel
private theorem refitP5_3_v_7 : pluckerChunk 199 62 62 27 261 32 31 cML_refitP5_3_v rIL_refitP5_3_v 1008 26 115 11371845 810057213 = (11451371, 823641552) := by decide +kernel
private theorem refitP5_3_v_8 : pluckerChunk 199 62 62 27 261 32 31 cML_refitP5_3_v rIL_refitP5_3_v 1008 26 89 11451371 823641552 = (11451371, 823641552) := by decide +kernel
private theorem refitP5_3_v_9 : pluckerChunk 199 62 62 27 261 32 31 cML_refitP5_3_v rIL_refitP5_3_v 1008 26 63 11451371 823641552 = (11451371, 823641552) := by decide +kernel
private theorem refitP5_3_v_10 : pluckerChunk 199 62 62 27 261 32 31 cML_refitP5_3_v rIL_refitP5_3_v 1008 26 37 11451371 823641552 = (11451371, 823641552) := by decide +kernel
private theorem refitP5_3_v_11 : pluckerChunk 199 62 62 27 261 32 31 cML_refitP5_3_v rIL_refitP5_3_v 1008 26 11 11451371 823641552 = (11451371, 823641552) := by decide +kernel
private theorem refitP5_3_v_12 : pluckerChunk 199 62 62 27 261 32 31 cML_refitP5_3_v rIL_refitP5_3_v 1008 11 0 11451371 823641552 = (11451371, 823641552) := by decide +kernel
private theorem refitP5_3_v : pluckerUGFast 199 62 62 27 261 32 = (11451371, 823641552) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_3_v root_refitP5_3_v cm_refitP5_3_v rl_refitP5_3_v
  rw [show 62 + 261 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, refitP5_3_v_0]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, refitP5_3_v_1]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, refitP5_3_v_2]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, refitP5_3_v_3]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, refitP5_3_v_4]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, refitP5_3_v_5]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, refitP5_3_v_6]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, refitP5_3_v_7]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, refitP5_3_v_8]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, refitP5_3_v_9]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, refitP5_3_v_10]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, refitP5_3_v_11]
  exact refitP5_3_v_12
private def cML_refitP5_3_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 657, 683, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005, 1007]
private def rIL_refitP5_3_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814, 852, 891, 930, 970]
private theorem cMF_refitP5_3_u : cFastB 62 62 27 261 62 62 = 1008 := by decide +kernel
private theorem root_refitP5_3_u : Nat.sqrt 1008 = 31 := by decide +kernel
private theorem cm_refitP5_3_u : buildCMid 62 62 27 261 (nmin (199 + 1) 62) 0 = cML_refitP5_3_u := by decide +kernel
private theorem rl_refitP5_3_u : buildRInf 20 1008 200 1 = rIL_refitP5_3_u := by decide +kernel
private theorem refitP5_3_u_0 : pluckerChunk 199 62 62 27 261 20 31 cML_refitP5_3_u rIL_refitP5_3_u 1008 26 297 0 0 = (290248, 6626500) := by decide +kernel
private theorem refitP5_3_u_1 : pluckerChunk 199 62 62 27 261 20 31 cML_refitP5_3_u rIL_refitP5_3_u 1008 26 271 290248 6626500 = (1989036, 49807059) := by decide +kernel
private theorem refitP5_3_u_2 : pluckerChunk 199 62 62 27 261 20 31 cML_refitP5_3_u rIL_refitP5_3_u 1008 26 245 1989036 49807059 = (5385841, 159469220) := by decide +kernel
private theorem refitP5_3_u_3 : pluckerChunk 199 62 62 27 261 20 31 cML_refitP5_3_u rIL_refitP5_3_u 1008 26 219 5385841 159469220 = (8356336, 324398643) := by decide +kernel
private theorem refitP5_3_u_4 : pluckerChunk 199 62 62 27 261 20 31 cML_refitP5_3_u rIL_refitP5_3_u 1008 26 193 8356336 324398643 = (10645428, 510919029) := by decide +kernel
private theorem refitP5_3_u_5 : pluckerChunk 199 62 62 27 261 20 31 cML_refitP5_3_u rIL_refitP5_3_u 1008 26 167 10645428 510919029 = (12253112, 683597639) := by decide +kernel
private theorem refitP5_3_u_6 : pluckerChunk 199 62 62 27 261 20 31 cML_refitP5_3_u rIL_refitP5_3_u 1008 26 141 12253112 683597639 = (13179393, 807001200) := by decide +kernel
private theorem refitP5_3_u_7 : pluckerChunk 199 62 62 27 261 20 31 cML_refitP5_3_u rIL_refitP5_3_u 1008 26 115 13179393 807001200 = (13468251, 852790757) := by decide +kernel
private theorem refitP5_3_u_8 : pluckerChunk 199 62 62 27 261 20 31 cML_refitP5_3_u rIL_refitP5_3_u 1008 26 89 13468251 852790757 = (13476741, 854348273) := by decide +kernel
private theorem refitP5_3_u_9 : pluckerChunk 199 62 62 27 261 20 31 cML_refitP5_3_u rIL_refitP5_3_u 1008 26 63 13476741 854348273 = (13476741, 854348273) := by decide +kernel
private theorem refitP5_3_u_10 : pluckerChunk 199 62 62 27 261 20 31 cML_refitP5_3_u rIL_refitP5_3_u 1008 26 37 13476741 854348273 = (13476741, 854348273) := by decide +kernel
private theorem refitP5_3_u_11 : pluckerChunk 199 62 62 27 261 20 31 cML_refitP5_3_u rIL_refitP5_3_u 1008 26 11 13476741 854348273 = (13476741, 854348273) := by decide +kernel
private theorem refitP5_3_u_12 : pluckerChunk 199 62 62 27 261 20 31 cML_refitP5_3_u rIL_refitP5_3_u 1008 11 0 13476741 854348273 = (13476741, 854348273) := by decide +kernel
private theorem refitP5_3_u : pluckerUGFast 199 62 62 27 261 20 = (13476741, 854348273) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_3_u root_refitP5_3_u cm_refitP5_3_u rl_refitP5_3_u
  rw [show 62 + 261 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, refitP5_3_u_0]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, refitP5_3_u_1]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, refitP5_3_u_2]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, refitP5_3_u_3]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, refitP5_3_u_4]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, refitP5_3_u_5]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, refitP5_3_u_6]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, refitP5_3_u_7]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, refitP5_3_u_8]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, refitP5_3_u_9]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, refitP5_3_u_10]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, refitP5_3_u_11]
  exact refitP5_3_u_12
theorem refitP5_3_checked2601_2900 : proved 2601 2900 refitP5_3 := by
  change skewCheck 2601 2900 25000 20 ⟨146,199,62,62,27,32,164⟩ = true
  exact skewCheck_of_vals refitP5_3_stats refitP5_3_rank refitP5_3_u refitP5_3_v (by decide +kernel)

def refitP5_4 : Device := ⟨⟨140,191,59,59,26,24,135⟩, 25000, 19⟩
private theorem refitP5_4_stats : triStatsFast 191 59 59 26 = (149175, 16374519, 5663538) := by decide +kernel
private theorem refitP5_4_rank_0 : triRankChunk 140 59 59 26 70 122 0 = 467568 := by decide +kernel
private theorem refitP5_4_rank_1 : triRankChunk 140 59 59 26 70 52 467568 = 3942774 := by decide +kernel
private theorem refitP5_4_rank_2 : triRankChunk 140 59 59 26 52 0 3942774 = 6082401 := by decide +kernel
private theorem refitP5_4_rank : triRankFastB 140 191 59 59 26 = 6082401 := by
  apply triRankFastB_of_chunk
  rw [show 191 + 1 = 70 + 122 by decide, triRankChunk_add, Nat.zero_add, refitP5_4_rank_0]
  rw [show 122 = 70 + 52 by decide, triRankChunk_add, Nat.zero_add, refitP5_4_rank_1]
  exact refitP5_4_rank_2
private def cML_refitP5_4_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_refitP5_4_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740, 781, 822, 864, 906]
private theorem cMF_refitP5_4_v : cFastB 59 59 26 250 59 59 = 918 := by decide +kernel
private theorem root_refitP5_4_v : Nat.sqrt 918 = 30 := by decide +kernel
private theorem cm_refitP5_4_v : buildCMid 59 59 26 250 (nmin (191 + 1) 59) 0 = cML_refitP5_4_v := by decide +kernel
private theorem rl_refitP5_4_v : buildRInf 24 918 200 1 = rIL_refitP5_4_v := by decide +kernel
private theorem refitP5_4_v_0 : pluckerChunk 191 59 59 26 250 24 30 cML_refitP5_4_v rIL_refitP5_4_v 918 26 283 0 0 = (269500, 7231160) := by decide +kernel
private theorem refitP5_4_v_1 : pluckerChunk 191 59 59 26 250 24 30 cML_refitP5_4_v rIL_refitP5_4_v 918 26 257 269500 7231160 = (1836000, 53329803) := by decide +kernel
private theorem refitP5_4_v_2 : pluckerChunk 191 59 59 26 250 24 30 cML_refitP5_4_v rIL_refitP5_4_v 918 26 231 1836000 53329803 = (4721930, 163249153) := by decide +kernel
private theorem refitP5_4_v_3 : pluckerChunk 191 59 59 26 250 24 30 cML_refitP5_4_v rIL_refitP5_4_v 918 26 205 4721930 163249153 = (7098382, 312466000) := by decide +kernel
private theorem refitP5_4_v_4 : pluckerChunk 191 59 59 26 250 24 30 cML_refitP5_4_v rIL_refitP5_4_v 918 26 179 7098382 312466000 = (8854266, 468281283) := by decide +kernel
private theorem refitP5_4_v_5 : pluckerChunk 191 59 59 26 250 24 30 cML_refitP5_4_v rIL_refitP5_4_v 918 26 153 8854266 468281283 = (9989582, 598425466) := by decide +kernel
private theorem refitP5_4_v_6 : pluckerChunk 191 59 59 26 250 24 30 cML_refitP5_4_v rIL_refitP5_4_v 918 26 127 9989582 598425466 = (10507494, 671072067) := by decide +kernel
private theorem refitP5_4_v_7 : pluckerChunk 191 59 59 26 250 24 30 cML_refitP5_4_v rIL_refitP5_4_v 918 26 101 10507494 671072067 = (10571316, 681569676) := by decide +kernel
private theorem refitP5_4_v_8 : pluckerChunk 191 59 59 26 250 24 30 cML_refitP5_4_v rIL_refitP5_4_v 918 26 75 10571316 681569676 = (10571316, 681569676) := by decide +kernel
private theorem refitP5_4_v_9 : pluckerChunk 191 59 59 26 250 24 30 cML_refitP5_4_v rIL_refitP5_4_v 918 26 49 10571316 681569676 = (10571316, 681569676) := by decide +kernel
private theorem refitP5_4_v_10 : pluckerChunk 191 59 59 26 250 24 30 cML_refitP5_4_v rIL_refitP5_4_v 918 26 23 10571316 681569676 = (10571316, 681569676) := by decide +kernel
private theorem refitP5_4_v_11 : pluckerChunk 191 59 59 26 250 24 30 cML_refitP5_4_v rIL_refitP5_4_v 918 23 0 10571316 681569676 = (10571316, 681569676) := by decide +kernel
private theorem refitP5_4_v : pluckerUGFast 191 59 59 26 250 24 = (10571316, 681569676) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_4_v root_refitP5_4_v cm_refitP5_4_v rl_refitP5_4_v
  rw [show 59 + 250 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, refitP5_4_v_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, refitP5_4_v_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, refitP5_4_v_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, refitP5_4_v_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, refitP5_4_v_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, refitP5_4_v_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, refitP5_4_v_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, refitP5_4_v_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, refitP5_4_v_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, refitP5_4_v_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, refitP5_4_v_10]
  exact refitP5_4_v_11
private def cML_refitP5_4_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_refitP5_4_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836, 874, 912]
private theorem cMF_refitP5_4_u : cFastB 59 59 26 250 59 59 = 918 := by decide +kernel
private theorem root_refitP5_4_u : Nat.sqrt 918 = 30 := by decide +kernel
private theorem cm_refitP5_4_u : buildCMid 59 59 26 250 (nmin (191 + 1) 59) 0 = cML_refitP5_4_u := by decide +kernel
private theorem rl_refitP5_4_u : buildRInf 19 918 200 1 = rIL_refitP5_4_u := by decide +kernel
private theorem refitP5_4_u_0 : pluckerChunk 191 59 59 26 250 19 30 cML_refitP5_4_u rIL_refitP5_4_u 918 26 283 0 0 = (278145, 6072240) := by decide +kernel
private theorem refitP5_4_u_1 : pluckerChunk 191 59 59 26 250 19 30 cML_refitP5_4_u rIL_refitP5_4_u 918 26 257 278145 6072240 = (1899765, 45678228) := by decide +kernel
private theorem refitP5_4_u_2 : pluckerChunk 191 59 59 26 250 19 30 cML_refitP5_4_u rIL_refitP5_4_u 918 26 231 1899765 45678228 = (4908913, 144265769) := by decide +kernel
private theorem refitP5_4_u_3 : pluckerChunk 191 59 59 26 250 19 30 cML_refitP5_4_u rIL_refitP5_4_u 918 26 205 4908913 144265769 = (7419785, 287679208) := by decide +kernel
private theorem refitP5_4_u_4 : pluckerChunk 191 59 59 26 250 19 30 cML_refitP5_4_u rIL_refitP5_4_u 918 26 179 7419785 287679208 = (9310089, 444680923) := by decide +kernel
private theorem refitP5_4_u_5 : pluckerChunk 191 59 59 26 250 19 30 cML_refitP5_4_u rIL_refitP5_4_u 918 26 153 9310089 444680923 = (10579825, 583001378) := by decide +kernel
private theorem refitP5_4_u_6 : pluckerChunk 191 59 59 26 250 19 30 cML_refitP5_4_u rIL_refitP5_4_u 918 26 127 10579825 583001378 = (11229618, 670454105) := by decide +kernel
private theorem refitP5_4_u_7 : pluckerChunk 191 59 59 26 250 19 30 cML_refitP5_4_u rIL_refitP5_4_u 918 26 101 11229618 670454105 = (11359509, 691119732) := by decide +kernel
private theorem refitP5_4_u_8 : pluckerChunk 191 59 59 26 250 19 30 cML_refitP5_4_u rIL_refitP5_4_u 918 26 75 11359509 691119732 = (11359565, 691130235) := by decide +kernel
private theorem refitP5_4_u_9 : pluckerChunk 191 59 59 26 250 19 30 cML_refitP5_4_u rIL_refitP5_4_u 918 26 49 11359565 691130235 = (11359565, 691130235) := by decide +kernel
private theorem refitP5_4_u_10 : pluckerChunk 191 59 59 26 250 19 30 cML_refitP5_4_u rIL_refitP5_4_u 918 26 23 11359565 691130235 = (11359565, 691130235) := by decide +kernel
private theorem refitP5_4_u_11 : pluckerChunk 191 59 59 26 250 19 30 cML_refitP5_4_u rIL_refitP5_4_u 918 23 0 11359565 691130235 = (11359565, 691130235) := by decide +kernel
private theorem refitP5_4_u : pluckerUGFast 191 59 59 26 250 19 = (11359565, 691130235) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_4_u root_refitP5_4_u cm_refitP5_4_u rl_refitP5_4_u
  rw [show 59 + 250 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, refitP5_4_u_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, refitP5_4_u_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, refitP5_4_u_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, refitP5_4_u_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, refitP5_4_u_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, refitP5_4_u_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, refitP5_4_u_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, refitP5_4_u_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, refitP5_4_u_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, refitP5_4_u_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, refitP5_4_u_10]
  exact refitP5_4_u_11
theorem refitP5_4_checked2601_2900 : proved 2601 2900 refitP5_4 := by
  change skewCheck 2601 2900 25000 19 ⟨140,191,59,59,26,24,135⟩ = true
  exact skewCheck_of_vals refitP5_4_stats refitP5_4_rank refitP5_4_u refitP5_4_v (by decide +kernel)

def refitP5_5 : Device := ⟨⟨87,119,35,35,14,12,129⟩, 25000, 11⟩
private theorem refitP5_5_stats : triStatsFast 119 35 35 14 = (33825, 2298835, 751870) := by decide +kernel
private theorem refitP5_5_rank_0 : triRankChunk 87 35 35 14 70 50 0 = 278991 := by decide +kernel
private theorem refitP5_5_rank_1 : triRankChunk 87 35 35 14 50 0 278991 = 865181 := by decide +kernel
private theorem refitP5_5_rank : triRankFastB 87 119 35 35 14 = 865181 := by
  apply triRankFastB_of_chunk
  rw [show 119 + 1 = 70 + 50 by decide, triRankChunk_add, Nat.zero_add, refitP5_5_rank_0]
  exact refitP5_5_rank_1
private def cML_refitP5_5_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327, 329]
private def rIL_refitP5_5_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318]
private theorem cMF_refitP5_5_v : cFastB 35 35 14 154 35 35 = 330 := by decide +kernel
private theorem root_refitP5_5_v : Nat.sqrt 330 = 18 := by decide +kernel
private theorem cm_refitP5_5_v : buildCMid 35 35 14 154 (nmin (119 + 1) 35) 0 = cML_refitP5_5_v := by decide +kernel
private theorem rl_refitP5_5_v : buildRInf 12 330 200 1 = rIL_refitP5_5_v := by decide +kernel
private theorem refitP5_5_v_0 : pluckerChunk 119 35 35 14 154 12 18 cML_refitP5_5_v rIL_refitP5_5_v 330 26 163 0 0 = (165760, 2460380) := by decide +kernel
private theorem refitP5_5_v_1 : pluckerChunk 119 35 35 14 154 12 18 cML_refitP5_5_v rIL_refitP5_5_v 330 26 137 165760 2460380 = (805709, 16514288) := by decide +kernel
private theorem refitP5_5_v_2 : pluckerChunk 119 35 35 14 154 12 18 cML_refitP5_5_v rIL_refitP5_5_v 330 26 111 805709 16514288 = (1289335, 38471509) := by decide +kernel
private theorem refitP5_5_v_3 : pluckerChunk 119 35 35 14 154 12 18 cML_refitP5_5_v rIL_refitP5_5_v 330 26 85 1289335 38471509 = (1549881, 56911502) := by decide +kernel
private theorem refitP5_5_v_4 : pluckerChunk 119 35 35 14 154 12 18 cML_refitP5_5_v rIL_refitP5_5_v 330 26 59 1549881 56911502 = (1604342, 61997978) := by decide +kernel
private theorem refitP5_5_v_5 : pluckerChunk 119 35 35 14 154 12 18 cML_refitP5_5_v rIL_refitP5_5_v 330 26 33 1604342 61997978 = (1604342, 61997978) := by decide +kernel
private theorem refitP5_5_v_6 : pluckerChunk 119 35 35 14 154 12 18 cML_refitP5_5_v rIL_refitP5_5_v 330 26 7 1604342 61997978 = (1604342, 61997978) := by decide +kernel
private theorem refitP5_5_v_7 : pluckerChunk 119 35 35 14 154 12 18 cML_refitP5_5_v rIL_refitP5_5_v 330 7 0 1604342 61997978 = (1604342, 61997978) := by decide +kernel
private theorem refitP5_5_v : pluckerUGFast 119 35 35 14 154 12 = (1604342, 61997978) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_5_v root_refitP5_5_v cm_refitP5_5_v rl_refitP5_5_v
  rw [show 35 + 154 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, refitP5_5_v_0]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, refitP5_5_v_1]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, refitP5_5_v_2]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, refitP5_5_v_3]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, refitP5_5_v_4]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, refitP5_5_v_5]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, refitP5_5_v_6]
  exact refitP5_5_v_7
private def cML_refitP5_5_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327, 329]
private def rIL_refitP5_5_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308]
private theorem cMF_refitP5_5_u : cFastB 35 35 14 154 35 35 = 330 := by decide +kernel
private theorem root_refitP5_5_u : Nat.sqrt 330 = 18 := by decide +kernel
private theorem cm_refitP5_5_u : buildCMid 35 35 14 154 (nmin (119 + 1) 35) 0 = cML_refitP5_5_u := by decide +kernel
private theorem rl_refitP5_5_u : buildRInf 11 330 200 1 = rIL_refitP5_5_u := by decide +kernel
private theorem refitP5_5_u_0 : pluckerChunk 119 35 35 14 154 11 18 cML_refitP5_5_u rIL_refitP5_5_u 330 26 163 0 0 = (167489, 2318504) := by decide +kernel
private theorem refitP5_5_u_1 : pluckerChunk 119 35 35 14 154 11 18 cML_refitP5_5_u rIL_refitP5_5_u 330 26 137 167489 2318504 = (816059, 15860060) := by decide +kernel
private theorem refitP5_5_u_2 : pluckerChunk 119 35 35 14 154 11 18 cML_refitP5_5_u rIL_refitP5_5_u 330 26 111 816059 15860060 = (1309695, 37696589) := by decide +kernel
private theorem refitP5_5_u_3 : pluckerChunk 119 35 35 14 154 11 18 cML_refitP5_5_u rIL_refitP5_5_u 330 26 85 1309695 37696589 = (1580251, 56536410) := by decide +kernel
private theorem refitP5_5_u_4 : pluckerChunk 119 35 35 14 154 11 18 cML_refitP5_5_u rIL_refitP5_5_u 330 26 59 1580251 56536410 = (1641873, 62234478) := by decide +kernel
private theorem refitP5_5_u_5 : pluckerChunk 119 35 35 14 154 11 18 cML_refitP5_5_u rIL_refitP5_5_u 330 26 33 1641873 62234478 = (1641873, 62234478) := by decide +kernel
private theorem refitP5_5_u_6 : pluckerChunk 119 35 35 14 154 11 18 cML_refitP5_5_u rIL_refitP5_5_u 330 26 7 1641873 62234478 = (1641873, 62234478) := by decide +kernel
private theorem refitP5_5_u_7 : pluckerChunk 119 35 35 14 154 11 18 cML_refitP5_5_u rIL_refitP5_5_u 330 7 0 1641873 62234478 = (1641873, 62234478) := by decide +kernel
private theorem refitP5_5_u : pluckerUGFast 119 35 35 14 154 11 = (1641873, 62234478) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_5_u root_refitP5_5_u cm_refitP5_5_u rl_refitP5_5_u
  rw [show 35 + 154 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, refitP5_5_u_0]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, refitP5_5_u_1]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, refitP5_5_u_2]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, refitP5_5_u_3]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, refitP5_5_u_4]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, refitP5_5_u_5]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, refitP5_5_u_6]
  exact refitP5_5_u_7
theorem refitP5_5_checked2601_2900 : proved 2601 2900 refitP5_5 := by
  change skewCheck 2601 2900 25000 11 ⟨87,119,35,35,14,12,129⟩ = true
  exact skewCheck_of_vals refitP5_5_stats refitP5_5_rank refitP5_5_u refitP5_5_v (by decide +kernel)

def refitP5_6 : Device := ⟨⟨74,101,29,29,12,7,110⟩, 25000, 9⟩
private theorem refitP5_6_stats : triStatsFast 101 29 29 12 = (20475, 1177644, 378313) := by decide +kernel
private theorem refitP5_6_rank_0 : triRankChunk 74 29 29 12 70 32 0 = 234636 := by decide +kernel
private theorem refitP5_6_rank_1 : triRankChunk 74 29 29 12 32 0 234636 = 449292 := by decide +kernel
private theorem refitP5_6_rank : triRankFastB 74 101 29 29 12 = 449292 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, refitP5_6_rank_0]
  exact refitP5_6_rank_1
private def cML_refitP5_6_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_refitP5_6_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222]
private theorem cMF_refitP5_6_v : cFastB 29 29 12 130 29 29 = 234 := by decide +kernel
private theorem root_refitP5_6_v : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_refitP5_6_v : buildCMid 29 29 12 130 (nmin (101 + 1) 29) 0 = cML_refitP5_6_v := by decide +kernel
private theorem rl_refitP5_6_v : buildRInf 7 234 200 1 = rIL_refitP5_6_v := by decide +kernel
private theorem refitP5_6_v_0 : pluckerChunk 101 29 29 12 130 7 15 cML_refitP5_6_v rIL_refitP5_6_v 234 26 133 0 0 = (143283, 1410996) := by decide +kernel
private theorem refitP5_6_v_1 : pluckerChunk 101 29 29 12 130 7 15 cML_refitP5_6_v rIL_refitP5_6_v 234 26 107 143283 1410996 = (547860, 9361027) := by decide +kernel
private theorem refitP5_6_v_2 : pluckerChunk 101 29 29 12 130 7 15 cML_refitP5_6_v rIL_refitP5_6_v 234 26 81 547860 9361027 = (802452, 20686926) := by decide +kernel
private theorem refitP5_6_v_3 : pluckerChunk 101 29 29 12 130 7 15 cML_refitP5_6_v rIL_refitP5_6_v 234 26 55 802452 20686926 = (899484, 27347762) := by decide +kernel
private theorem refitP5_6_v_4 : pluckerChunk 101 29 29 12 130 7 15 cML_refitP5_6_v rIL_refitP5_6_v 234 26 29 899484 27347762 = (902819, 27645847) := by decide +kernel
private theorem refitP5_6_v_5 : pluckerChunk 101 29 29 12 130 7 15 cML_refitP5_6_v rIL_refitP5_6_v 234 26 3 902819 27645847 = (902819, 27645847) := by decide +kernel
private theorem refitP5_6_v_6 : pluckerChunk 101 29 29 12 130 7 15 cML_refitP5_6_v rIL_refitP5_6_v 234 3 0 902819 27645847 = (902819, 27645847) := by decide +kernel
private theorem refitP5_6_v : pluckerUGFast 101 29 29 12 130 7 = (902819, 27645847) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_6_v root_refitP5_6_v cm_refitP5_6_v rl_refitP5_6_v
  rw [show 29 + 130 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, refitP5_6_v_0]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, refitP5_6_v_1]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, refitP5_6_v_2]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, refitP5_6_v_3]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, refitP5_6_v_4]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, refitP5_6_v_5]
  exact refitP5_6_v_6
private def cML_refitP5_6_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_refitP5_6_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226]
private theorem cMF_refitP5_6_u : cFastB 29 29 12 130 29 29 = 234 := by decide +kernel
private theorem root_refitP5_6_u : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_refitP5_6_u : buildCMid 29 29 12 130 (nmin (101 + 1) 29) 0 = cML_refitP5_6_u := by decide +kernel
private theorem rl_refitP5_6_u : buildRInf 9 234 200 1 = rIL_refitP5_6_u := by decide +kernel
private theorem refitP5_6_u_0 : pluckerChunk 101 29 29 12 130 9 15 cML_refitP5_6_u rIL_refitP5_6_u 234 26 133 0 0 = (139825, 1656710) := by decide +kernel
private theorem refitP5_6_u_1 : pluckerChunk 101 29 29 12 130 9 15 cML_refitP5_6_u rIL_refitP5_6_u 234 26 107 139825 1656710 = (529955, 10245412) := by decide +kernel
private theorem refitP5_6_u_2 : pluckerChunk 101 29 29 12 130 9 15 cML_refitP5_6_u rIL_refitP5_6_u 234 26 81 529955 10245412 = (768921, 21484029) := by decide +kernel
private theorem refitP5_6_u_3 : pluckerChunk 101 29 29 12 130 9 15 cML_refitP5_6_u rIL_refitP5_6_u 234 26 55 768921 21484029 = (850998, 27301013) := by decide +kernel
private theorem refitP5_6_u_4 : pluckerChunk 101 29 29 12 130 9 15 cML_refitP5_6_u rIL_refitP5_6_u 234 26 29 850998 27301013 = (852240, 27415568) := by decide +kernel
private theorem refitP5_6_u_5 : pluckerChunk 101 29 29 12 130 9 15 cML_refitP5_6_u rIL_refitP5_6_u 234 26 3 852240 27415568 = (852240, 27415568) := by decide +kernel
private theorem refitP5_6_u_6 : pluckerChunk 101 29 29 12 130 9 15 cML_refitP5_6_u rIL_refitP5_6_u 234 3 0 852240 27415568 = (852240, 27415568) := by decide +kernel
private theorem refitP5_6_u : pluckerUGFast 101 29 29 12 130 9 = (852240, 27415568) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_6_u root_refitP5_6_u cm_refitP5_6_u rl_refitP5_6_u
  rw [show 29 + 130 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, refitP5_6_u_0]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, refitP5_6_u_1]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, refitP5_6_u_2]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, refitP5_6_u_3]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, refitP5_6_u_4]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, refitP5_6_u_5]
  exact refitP5_6_u_6
theorem refitP5_6_checked2601_2900 : proved 2601 2900 refitP5_6 := by
  change skewCheck 2601 2900 25000 9 ⟨74,101,29,29,12,7,110⟩ = true
  exact skewCheck_of_vals refitP5_6_stats refitP5_6_rank refitP5_6_u refitP5_6_v (by decide +kernel)

def refitP5_7 : Device := ⟨⟨62,85,25,25,10,5,125⟩, 25000, 8⟩
private theorem refitP5_7_stats : triStatsFast 85 25 25 10 = (12936, 627880, 204710) := by decide +kernel
private theorem refitP5_7_rank_0 : triRankChunk 62 25 25 10 70 16 0 = 196305 := by decide +kernel
private theorem refitP5_7_rank_1 : triRankChunk 62 25 25 10 16 0 196305 = 236037 := by decide +kernel
private theorem refitP5_7_rank : triRankFastB 62 85 25 25 10 = 236037 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 70 + 16 by decide, triRankChunk_add, Nat.zero_add, refitP5_7_rank_0]
  exact refitP5_7_rank_1
private def cML_refitP5_7_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_refitP5_7_v : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165]
private theorem cMF_refitP5_7_v : cFastB 25 25 10 110 25 25 = 176 := by decide +kernel
private theorem root_refitP5_7_v : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_refitP5_7_v : buildCMid 25 25 10 110 (nmin (85 + 1) 25) 0 = cML_refitP5_7_v := by decide +kernel
private theorem rl_refitP5_7_v : buildRInf 5 176 200 1 = rIL_refitP5_7_v := by decide +kernel
private theorem refitP5_7_v_0 : pluckerChunk 85 25 25 10 110 5 13 cML_refitP5_7_v rIL_refitP5_7_v 176 26 109 0 0 = (118143, 933081) := by decide +kernel
private theorem refitP5_7_v_1 : pluckerChunk 85 25 25 10 110 5 13 cML_refitP5_7_v rIL_refitP5_7_v 176 26 83 118143 933081 = (357984, 5770967) := by decide +kernel
private theorem refitP5_7_v_2 : pluckerChunk 85 25 25 10 110 5 13 cML_refitP5_7_v rIL_refitP5_7_v 176 26 57 357984 5770967 = (479560, 11239807) := by decide +kernel
private theorem refitP5_7_v_3 : pluckerChunk 85 25 25 10 110 5 13 cML_refitP5_7_v rIL_refitP5_7_v 176 26 31 479560 11239807 = (497680, 12435493) := by decide +kernel
private theorem refitP5_7_v_4 : pluckerChunk 85 25 25 10 110 5 13 cML_refitP5_7_v rIL_refitP5_7_v 176 26 5 497680 12435493 = (497680, 12435493) := by decide +kernel
private theorem refitP5_7_v_5 : pluckerChunk 85 25 25 10 110 5 13 cML_refitP5_7_v rIL_refitP5_7_v 176 5 0 497680 12435493 = (497680, 12435493) := by decide +kernel
private theorem refitP5_7_v : pluckerUGFast 85 25 25 10 110 5 = (497680, 12435493) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_7_v root_refitP5_7_v cm_refitP5_7_v rl_refitP5_7_v
  rw [show 25 + 110 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, refitP5_7_v_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, refitP5_7_v_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, refitP5_7_v_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, refitP5_7_v_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, refitP5_7_v_4]
  exact refitP5_7_v_5
private def cML_refitP5_7_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_refitP5_7_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164]
private theorem cMF_refitP5_7_u : cFastB 25 25 10 110 25 25 = 176 := by decide +kernel
private theorem root_refitP5_7_u : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_refitP5_7_u : buildCMid 25 25 10 110 (nmin (85 + 1) 25) 0 = cML_refitP5_7_u := by decide +kernel
private theorem rl_refitP5_7_u : buildRInf 8 176 200 1 = rIL_refitP5_7_u := by decide +kernel
private theorem refitP5_7_u_0 : pluckerChunk 85 25 25 10 110 8 13 cML_refitP5_7_u rIL_refitP5_7_u 176 26 109 0 0 = (112995, 1231617) := by decide +kernel
private theorem refitP5_7_u_1 : pluckerChunk 85 25 25 10 110 8 13 cML_refitP5_7_u rIL_refitP5_7_u 176 26 83 112995 1231617 = (335248, 6551907) := by decide +kernel
private theorem refitP5_7_u_2 : pluckerChunk 85 25 25 10 110 8 13 cML_refitP5_7_u rIL_refitP5_7_u 176 26 57 335248 6551907 = (438624, 11591377) := by decide +kernel
private theorem refitP5_7_u_3 : pluckerChunk 85 25 25 10 110 8 13 cML_refitP5_7_u rIL_refitP5_7_u 176 26 31 438624 11591377 = (448114, 12248772) := by decide +kernel
private theorem refitP5_7_u_4 : pluckerChunk 85 25 25 10 110 8 13 cML_refitP5_7_u rIL_refitP5_7_u 176 26 5 448114 12248772 = (448114, 12248772) := by decide +kernel
private theorem refitP5_7_u_5 : pluckerChunk 85 25 25 10 110 8 13 cML_refitP5_7_u rIL_refitP5_7_u 176 5 0 448114 12248772 = (448114, 12248772) := by decide +kernel
private theorem refitP5_7_u : pluckerUGFast 85 25 25 10 110 8 = (448114, 12248772) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_7_u root_refitP5_7_u cm_refitP5_7_u rl_refitP5_7_u
  rw [show 25 + 110 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, refitP5_7_u_0]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, refitP5_7_u_1]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, refitP5_7_u_2]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, refitP5_7_u_3]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, refitP5_7_u_4]
  exact refitP5_7_u_5
theorem refitP5_7_checked2601_2900 : proved 2601 2900 refitP5_7 := by
  change skewCheck 2601 2900 25000 8 ⟨62,85,25,25,10,5,125⟩ = true
  exact skewCheck_of_vals refitP5_7_stats refitP5_7_rank refitP5_7_u refitP5_7_v (by decide +kernel)


end Koala7039.Projection.Cases
