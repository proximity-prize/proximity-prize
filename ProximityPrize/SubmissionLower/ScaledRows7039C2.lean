import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet2 : Device := ⟨⟨174, 239, 68, 64, 25, 64, 716⟩, 20000000, 25⟩

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 611, 637, 663, 689, 715, 741, 767, 793, 819, 844, 868, 891, 913, 934, 954, 973, 991, 1008, 1024, 1039, 1053, 1066, 1078, 1089, 1099, 1108, 1116, 1123, 1129]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747, 789, 831, 874, 917, 961, 1005, 1050, 1095]
private theorem hMF_z2 : cFastB 68 64 25 307 64 68 = 1134 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 1134 = 33 := by decide +kernel
private theorem hML_z2 : buildCMid 68 64 25 307 (nmin (239 + 1) 64) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 25 1134 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 239 68 64 25 307 25 33 cML_z2 rIL_z2 1134 40 335 0 0 = (1168951, 33907305) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 239 68 64 25 307 25 33 cML_z2 rIL_z2 1134 40 295 1168951 33907305 = (7311475, 250904310) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 239 68 64 25 307 25 33 cML_z2 rIL_z2 1134 40 255 7311475 250904310 = (13677595, 667273270) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 239 68 64 25 307 25 33 cML_z2 rIL_z2 1134 40 215 13677595 667273270 = (18229315, 1146077430) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 239 68 64 25 307 25 33 cML_z2 rIL_z2 1134 40 175 18229315 1146077430 = (20966635, 1542164790) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 239 68 64 25 307 25 33 cML_z2 rIL_z2 1134 40 135 20966635 1542164790 = (21918116, 1715857406) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 239 68 64 25 307 25 33 cML_z2 rIL_z2 1134 40 95 21918116 1715857406 = (21942105, 1721096696) := by decide +kernel
private theorem hPK_z2_7 : pluckerChunk 239 68 64 25 307 25 33 cML_z2 rIL_z2 1134 40 55 21942105 1721096696 = (21942105, 1721096696) := by decide +kernel
private theorem hPK_z2_8 : pluckerChunk 239 68 64 25 307 25 33 cML_z2 rIL_z2 1134 40 15 21942105 1721096696 = (21942105, 1721096696) := by decide +kernel
private theorem hPK_z2_9 : pluckerChunk 239 68 64 25 307 25 33 cML_z2 rIL_z2 1134 15 0 21942105 1721096696 = (21942105, 1721096696) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 239 68 64 25 307 25 = (21942105, 1721096696) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 68 + 307 = 40 + 335 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 335 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_6]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_7]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_8]
  exact hPK_z2_9
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 611, 637, 663, 689, 715, 741, 767, 793, 819, 844, 868, 891, 913, 934, 954, 973, 991, 1008, 1024, 1039, 1053, 1066, 1078, 1089, 1099, 1108, 1116, 1123, 1129]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem hMF_v2 : cFastB 68 64 25 307 64 68 = 1134 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 1134 = 33 := by decide +kernel
private theorem hML_v2 : buildCMid 68 64 25 307 (nmin (239 + 1) 64) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 64 1134 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 239 68 64 25 = (233924, 31778381, 9990431) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 174 68 64 25 80 160 0 = 573647 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 174 68 64 25 80 80 573647 = 5639570 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 174 68 64 25 80 0 5639570 = 11933085 := by decide +kernel
private theorem hTR_v2 : triRankFastB 174 239 68 64 25 = 11933085 := by
  apply triRankFastB_of_chunk
  rw [show 239 + 1 = 80 + 160 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 160 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 239 68 64 25 307 64 33 cML_v2 rIL_v2 1134 40 335 0 0 = (936901, 63723273) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 239 68 64 25 307 64 33 cML_v2 rIL_v2 1134 40 295 936901 63723273 = (5703132, 418706160) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 239 68 64 25 307 64 33 cML_v2 rIL_v2 1134 40 255 5703132 418706160 = (10280732, 897840760) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 239 68 64 25 307 64 33 cML_v2 rIL_v2 1134 40 215 10280732 897840760 = (13043932, 1296328960) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 239 68 64 25 307 64 33 cML_v2 rIL_v2 1134 40 175 13043932 1296328960 = (14017146, 1473652685) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 239 68 64 25 307 64 33 cML_v2 rIL_v2 1134 40 135 14017146 1473652685 = (14040750, 1478806563) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 239 68 64 25 307 64 33 cML_v2 rIL_v2 1134 40 95 14040750 1478806563 = (14040750, 1478806563) := by decide +kernel
private theorem hPK_v2_7 : pluckerChunk 239 68 64 25 307 64 33 cML_v2 rIL_v2 1134 40 55 14040750 1478806563 = (14040750, 1478806563) := by decide +kernel
private theorem hPK_v2_8 : pluckerChunk 239 68 64 25 307 64 33 cML_v2 rIL_v2 1134 40 15 14040750 1478806563 = (14040750, 1478806563) := by decide +kernel
private theorem hPK_v2_9 : pluckerChunk 239 68 64 25 307 64 33 cML_v2 rIL_v2 1134 15 0 14040750 1478806563 = (14040750, 1478806563) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 239 68 64 25 307 64 = (14040750, 1478806563) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 68 + 307 = 40 + 335 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 335 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_6]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_7]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_8]
  exact hPK_v2_9

theorem entry2_2601 : proved 2601 2900 sheet2 := by
  change skewCheck 2601 2900 20000000 25 ⟨174, 239, 68, 64, 25, 64, 716⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

def sheet18 : Device := ⟨⟨135, 185, 55, 55, 22, 38, 238⟩, 8500000, 18⟩

private def cML_z18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 551, 572, 592, 611, 629, 646, 662, 677, 691, 704, 716, 727, 737, 746, 754, 761, 767, 772, 776, 779, 781]
private def rIL_z18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747]
private theorem hMF_z18 : cFastB 55 55 22 240 55 55 = 782 := by decide +kernel
private theorem hsB_z18 : Nat.sqrt 782 = 27 := by decide +kernel
private theorem hML_z18 : buildCMid 55 55 22 240 (nmin (185 + 1) 55) 0 = cML_z18 := by decide +kernel
private theorem hRL_z18 : buildRInf 18 782 200 1 = rIL_z18 := by decide +kernel
private theorem hPK_z18_0 : pluckerChunk 185 55 55 22 240 18 27 cML_z18 rIL_z18 782 40 255 0 0 = (889301, 19579915) := by decide +kernel
private theorem hPK_z18_1 : pluckerChunk 185 55 55 22 240 18 27 cML_z18 rIL_z18 782 40 215 889301 19579915 = (4505576, 137174259) := by decide +kernel
private theorem hPK_z18_2 : pluckerChunk 185 55 55 22 240 18 27 cML_z18 rIL_z18 782 40 175 4505576 137174259 = (7296976, 327445399) := by decide +kernel
private theorem hPK_z18_3 : pluckerChunk 185 55 55 22 240 18 27 cML_z18 rIL_z18 782 40 135 7296976 327445399 = (8837176, 492665339) := by decide +kernel
private theorem hPK_z18_4 : pluckerChunk 185 55 55 22 240 18 27 cML_z18 rIL_z18 782 40 95 8837176 492665339 = (9198476, 544172225) := by decide +kernel
private theorem hPK_z18_5 : pluckerChunk 185 55 55 22 240 18 27 cML_z18 rIL_z18 782 40 55 9198476 544172225 = (9198511, 544178595) := by decide +kernel
private theorem hPK_z18_6 : pluckerChunk 185 55 55 22 240 18 27 cML_z18 rIL_z18 782 40 15 9198511 544178595 = (9198511, 544178595) := by decide +kernel
private theorem hPK_z18_7 : pluckerChunk 185 55 55 22 240 18 27 cML_z18 rIL_z18 782 15 0 9198511 544178595 = (9198511, 544178595) := by decide +kernel
private theorem hPK_z18 : pluckerUGFast 185 55 55 22 240 18 = (9198511, 544178595) := by
  apply pluckerUGFast_of_chunk hMF_z18 hsB_z18 hML_z18 hRL_z18
  rw [show 55 + 240 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_z18_0]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_z18_1]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_z18_2]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_z18_3]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_z18_4]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_z18_5]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_z18_6]
  exact hPK_z18_7
private def cML_v18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 551, 572, 592, 611, 629, 646, 662, 677, 691, 704, 716, 727, 737, 746, 754, 761, 767, 772, 776, 779, 781]
private def rIL_v18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768]
private theorem hMF_v18 : cFastB 55 55 22 240 55 55 = 782 := by decide +kernel
private theorem hsB_v18 : Nat.sqrt 782 = 27 := by decide +kernel
private theorem hML_v18 : buildCMid 55 55 22 240 (nmin (185 + 1) 55) 0 = cML_v18 := by decide +kernel
private theorem hRL_v18 : buildRInf 38 782 200 1 = rIL_v18 := by decide +kernel
private theorem hTS_v18 : triStatsFast 185 55 55 22 = (123947, 13114531, 4341480) := by decide +kernel
private theorem hTR_v18_0 : triRankChunk 135 55 55 22 80 106 0 = 597168 := by decide +kernel
private theorem hTR_v18_1 : triRankChunk 135 55 55 22 80 26 597168 = 4500504 := by decide +kernel
private theorem hTR_v18_2 : triRankChunk 135 55 55 22 26 0 4500504 = 4880234 := by decide +kernel
private theorem hTR_v18 : triRankFastB 135 185 55 55 22 = 4880234 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_v18_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_v18_1]
  exact hTR_v18_2
private theorem hPK_v18_0 : pluckerChunk 185 55 55 22 240 38 27 cML_v18 rIL_v18 782 40 255 0 0 = (770301, 32371155) := by decide +kernel
private theorem hPK_v18_1 : pluckerChunk 185 55 55 22 240 38 27 cML_v18 rIL_v18 782 40 215 770301 32371155 = (3804547, 192671429) := by decide +kernel
private theorem hPK_v18_2 : pluckerChunk 185 55 55 22 240 38 27 cML_v18 rIL_v18 782 40 175 3804547 192671429 = (5947947, 382641049) := by decide +kernel
private theorem hPK_v18_3 : pluckerChunk 185 55 55 22 240 38 27 cML_v18 rIL_v18 782 40 135 5947947 382641049 = (6841932, 495959479) := by decide +kernel
private theorem hPK_v18_4 : pluckerChunk 185 55 55 22 240 38 27 cML_v18 rIL_v18 782 40 95 6841932 495959479 = (6891167, 503847009) := by decide +kernel
private theorem hPK_v18_5 : pluckerChunk 185 55 55 22 240 38 27 cML_v18 rIL_v18 782 40 55 6891167 503847009 = (6891167, 503847009) := by decide +kernel
private theorem hPK_v18_6 : pluckerChunk 185 55 55 22 240 38 27 cML_v18 rIL_v18 782 40 15 6891167 503847009 = (6891167, 503847009) := by decide +kernel
private theorem hPK_v18_7 : pluckerChunk 185 55 55 22 240 38 27 cML_v18 rIL_v18 782 15 0 6891167 503847009 = (6891167, 503847009) := by decide +kernel
private theorem hPK_v18 : pluckerUGFast 185 55 55 22 240 38 = (6891167, 503847009) := by
  apply pluckerUGFast_of_chunk hMF_v18 hsB_v18 hML_v18 hRL_v18
  rw [show 55 + 240 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_v18_0]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_v18_1]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_v18_2]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_v18_3]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_v18_4]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_v18_5]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_v18_6]
  exact hPK_v18_7

theorem entry18_2601 : proved 2601 2900 sheet18 := by
  change skewCheck 2601 2900 8500000 18 ⟨135, 185, 55, 55, 22, 38, 238⟩ = true
  exact skewCheck_of_vals hTS_v18 hTR_v18 hPK_z18 hPK_v18 (by decide +kernel)

def sheet34 : Device := ⟨⟨95, 130, 37, 37, 14, 25, 420⟩, 8500000, 12⟩

private def cML_z34 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 269, 282, 294, 305, 315, 324, 332, 339, 345, 350, 354, 357, 359]
private def rIL_z34 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342]
private theorem hMF_z34 : cFastB 37 37 14 167 37 37 = 360 := by decide +kernel
private theorem hsB_z34 : Nat.sqrt 360 = 18 := by decide +kernel
private theorem hML_z34 : buildCMid 37 37 14 167 (nmin (130 + 1) 37) 0 = cML_z34 := by decide +kernel
private theorem hRL_z34 : buildRInf 12 360 200 1 = rIL_z34 := by decide +kernel
private theorem hPK_z34_0 : pluckerChunk 130 37 37 14 167 12 18 cML_z34 rIL_z34 360 40 164 0 0 = (580215, 9466844) := by decide +kernel
private theorem hPK_z34_1 : pluckerChunk 130 37 37 14 167 12 18 cML_z34 rIL_z34 360 40 124 580215 9466844 = (1632592, 49285980) := by decide +kernel
private theorem hPK_z34_2 : pluckerChunk 130 37 37 14 167 12 18 cML_z34 rIL_z34 360 40 84 1632592 49285980 = (2109153, 85455903) := by decide +kernel
private theorem hPK_z34_3 : pluckerChunk 130 37 37 14 167 12 18 cML_z34 rIL_z34 360 40 44 2109153 85455903 = (2145761, 89378004) := by decide +kernel
private theorem hPK_z34_4 : pluckerChunk 130 37 37 14 167 12 18 cML_z34 rIL_z34 360 40 4 2145761 89378004 = (2145761, 89378004) := by decide +kernel
private theorem hPK_z34_5 : pluckerChunk 130 37 37 14 167 12 18 cML_z34 rIL_z34 360 4 0 2145761 89378004 = (2145761, 89378004) := by decide +kernel
private theorem hPK_z34 : pluckerUGFast 130 37 37 14 167 12 = (2145761, 89378004) := by
  apply pluckerUGFast_of_chunk hMF_z34 hsB_z34 hML_z34 hRL_z34
  rw [show 37 + 167 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_z34_0]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_z34_1]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_z34_2]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_z34_3]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_z34_4]
  exact hPK_z34_5
private def cML_v34 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 269, 282, 294, 305, 315, 324, 332, 339, 345, 350, 354, 357, 359]
private def rIL_v34 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331]
private theorem hMF_v34 : cFastB 37 37 14 167 37 37 = 360 := by decide +kernel
private theorem hsB_v34 : Nat.sqrt 360 = 18 := by decide +kernel
private theorem hML_v34 : buildCMid 37 37 14 167 (nmin (130 + 1) 37) 0 = cML_v34 := by decide +kernel
private theorem hRL_v34 : buildRInf 25 360 200 1 = rIL_v34 := by decide +kernel
private theorem hTS_v34 : triStatsFast 130 37 37 14 = (40500, 2995140, 945780) := by decide +kernel
private theorem hTR_v34_0 : triRankChunk 95 37 37 14 80 51 0 = 413579 := by decide +kernel
private theorem hTR_v34_1 : triRankChunk 95 37 37 14 51 0 413579 = 1136339 := by decide +kernel
private theorem hTR_v34 : triRankFastB 95 130 37 37 14 = 1136339 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_v34_0]
  exact hTR_v34_1
private theorem hPK_v34_0 : pluckerChunk 130 37 37 14 167 25 18 cML_v34 rIL_v34 360 40 164 0 0 = (504948, 14817506) := by decide +kernel
private theorem hPK_v34_1 : pluckerChunk 130 37 37 14 167 25 18 cML_v34 rIL_v34 360 40 124 504948 14817506 = (1363108, 58585226) := by decide +kernel
private theorem hPK_v34_2 : pluckerChunk 130 37 37 14 167 25 18 cML_v34 rIL_v34 360 40 84 1363108 58585226 = (1648432, 83495026) := by decide +kernel
private theorem hPK_v34_3 : pluckerChunk 130 37 37 14 167 25 18 cML_v34 rIL_v34 360 40 44 1648432 83495026 = (1650067, 83691673) := by decide +kernel
private theorem hPK_v34_4 : pluckerChunk 130 37 37 14 167 25 18 cML_v34 rIL_v34 360 40 4 1650067 83691673 = (1650067, 83691673) := by decide +kernel
private theorem hPK_v34_5 : pluckerChunk 130 37 37 14 167 25 18 cML_v34 rIL_v34 360 4 0 1650067 83691673 = (1650067, 83691673) := by decide +kernel
private theorem hPK_v34 : pluckerUGFast 130 37 37 14 167 25 = (1650067, 83691673) := by
  apply pluckerUGFast_of_chunk hMF_v34 hsB_v34 hML_v34 hRL_v34
  rw [show 37 + 167 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_v34_0]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_v34_1]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_v34_2]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_v34_3]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_v34_4]
  exact hPK_v34_5

theorem entry34_2601 : proved 2601 2900 sheet34 := by
  change skewCheck 2601 2900 8500000 12 ⟨95, 130, 37, 37, 14, 25, 420⟩ = true
  exact skewCheck_of_vals hTS_v34 hTR_v34 hPK_z34 hPK_v34 (by decide +kernel)

def sheet50 : Device := ⟨⟨80, 109, 36, 36, 15, 18, 115⟩, 125, 0⟩

private def cML_z50 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349, 351]
private def rIL_z50 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342]
private theorem hMF_z50 : cFastB 36 36 15 145 36 36 = 352 := by decide +kernel
private theorem hsB_z50 : Nat.sqrt 352 = 18 := by decide +kernel
private theorem hML_z50 : buildCMid 36 36 15 145 (nmin (109 + 1) 36) 0 = cML_z50 := by decide +kernel
private theorem hRL_z50 : buildRInf 0 352 200 1 = rIL_z50 := by decide +kernel
private theorem hPK_z50_0 : pluckerChunk 109 36 36 15 145 0 18 cML_z50 rIL_z50 352 40 141 0 0 = (530137, 2199117) := by decide +kernel
private theorem hPK_z50_1 : pluckerChunk 109 36 36 15 145 0 18 cML_z50 rIL_z50 352 40 101 530137 2199117 = (1535726, 21544854) := by decide +kernel
private theorem hPK_z50_2 : pluckerChunk 109 36 36 15 145 0 18 cML_z50 rIL_z50 352 40 61 1535726 21544854 = (2001226, 47007698) := by decide +kernel
private theorem hPK_z50_3 : pluckerChunk 109 36 36 15 145 0 18 cML_z50 rIL_z50 352 40 21 2001226 47007698 = (2044412, 50686985) := by decide +kernel
private theorem hPK_z50_4 : pluckerChunk 109 36 36 15 145 0 18 cML_z50 rIL_z50 352 21 0 2044412 50686985 = (2044412, 50686985) := by decide +kernel
private theorem hPK_z50 : pluckerUGFast 109 36 36 15 145 0 = (2044412, 50686985) := by
  apply pluckerUGFast_of_chunk hMF_z50 hsB_z50 hML_z50 hRL_z50
  rw [show 36 + 145 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_z50_0]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_z50_1]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_z50_2]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_z50_3]
  exact hPK_z50_4
private def cML_v50 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349, 351]
private def rIL_v50 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328]
private theorem hMF_v50 : cFastB 36 36 15 145 36 36 = 352 := by decide +kernel
private theorem hsB_v50 : Nat.sqrt 352 = 18 := by decide +kernel
private theorem hML_v50 : buildCMid 36 36 15 145 (nmin (109 + 1) 36) 0 = cML_v50 := by decide +kernel
private theorem hRL_v50 : buildRInf 18 352 200 1 = rIL_v50 := by decide +kernel
private theorem hTS_v50 : triStatsFast 109 36 36 15 = (32384, 2045560, 741584) := by decide +kernel
private theorem hTR_v50_0 : triRankChunk 80 36 36 15 80 30 0 = 498820 := by decide +kernel
private theorem hTR_v50_1 : triRankChunk 80 36 36 15 30 0 498820 = 751030 := by decide +kernel
private theorem hTR_v50 : triRankFastB 80 109 36 36 15 = 751030 := by
  apply triRankFastB_of_chunk
  rw [show 109 + 1 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_v50_0]
  exact hTR_v50_1
private theorem hPK_v50_0 : pluckerChunk 109 36 36 15 145 18 18 cML_v50 rIL_v50 352 40 141 0 0 = (424459, 9512209) := by decide +kernel
private theorem hPK_v50_1 : pluckerChunk 109 36 36 15 145 18 18 cML_v50 rIL_v50 352 40 101 424459 9512209 = (1064379, 37671889) := by decide +kernel
private theorem hPK_v50_2 : pluckerChunk 109 36 36 15 145 18 18 cML_v50 rIL_v50 352 40 61 1064379 37671889 = (1182965, 46796405) := by decide +kernel
private theorem hPK_v50_3 : pluckerChunk 109 36 36 15 145 18 18 cML_v50 rIL_v50 352 40 21 1182965 46796405 = (1182965, 46796405) := by decide +kernel
private theorem hPK_v50_4 : pluckerChunk 109 36 36 15 145 18 18 cML_v50 rIL_v50 352 21 0 1182965 46796405 = (1182965, 46796405) := by decide +kernel
private theorem hPK_v50 : pluckerUGFast 109 36 36 15 145 18 = (1182965, 46796405) := by
  apply pluckerUGFast_of_chunk hMF_v50 hsB_v50 hML_v50 hRL_v50
  rw [show 36 + 145 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_v50_0]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_v50_1]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_v50_2]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_v50_3]
  exact hPK_v50_4

theorem entry50_3001 : proved 3001 3322 sheet50 := by
  change skewCheck 3001 3322 125 0 ⟨80, 109, 36, 36, 15, 18, 115⟩ = true
  exact skewCheck_of_vals hTS_v50 hTR_v50 hPK_z50 hPK_v50 (by decide +kernel)

def sheet66 : Device := ⟨⟨62, 85, 25, 25, 10, 5, 97⟩, 25000, 8⟩

private def cML_z66 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_z66 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164]
private theorem hMF_z66 : cFastB 25 25 10 110 25 25 = 176 := by decide +kernel
private theorem hsB_z66 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem hML_z66 : buildCMid 25 25 10 110 (nmin (85 + 1) 25) 0 = cML_z66 := by decide +kernel
private theorem hRL_z66 : buildRInf 8 176 200 1 = rIL_z66 := by decide +kernel
private theorem hPK_z66_0 : pluckerChunk 85 25 25 10 110 8 13 cML_z66 rIL_z66 176 40 95 0 0 = (247408, 3758443) := by decide +kernel
private theorem hPK_z66_1 : pluckerChunk 85 25 25 10 110 8 13 cML_z66 rIL_z66 176 40 55 247408 3758443 = (441653, 11790477) := by decide +kernel
private theorem hPK_z66_2 : pluckerChunk 85 25 25 10 110 8 13 cML_z66 rIL_z66 176 40 15 441653 11790477 = (448114, 12248772) := by decide +kernel
private theorem hPK_z66_3 : pluckerChunk 85 25 25 10 110 8 13 cML_z66 rIL_z66 176 15 0 448114 12248772 = (448114, 12248772) := by decide +kernel
private theorem hPK_z66 : pluckerUGFast 85 25 25 10 110 8 = (448114, 12248772) := by
  apply pluckerUGFast_of_chunk hMF_z66 hsB_z66 hML_z66 hRL_z66
  rw [show 25 + 110 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_z66_0]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_z66_1]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_z66_2]
  exact hPK_z66_3
private def cML_v66 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_v66 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165]
private theorem hMF_v66 : cFastB 25 25 10 110 25 25 = 176 := by decide +kernel
private theorem hsB_v66 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem hML_v66 : buildCMid 25 25 10 110 (nmin (85 + 1) 25) 0 = cML_v66 := by decide +kernel
private theorem hRL_v66 : buildRInf 5 176 200 1 = rIL_v66 := by decide +kernel
private theorem hTS_v66 : triStatsFast 85 25 25 10 = (12936, 627880, 204710) := by decide +kernel
private theorem hTR_v66_0 : triRankChunk 62 25 25 10 80 6 0 = 232775 := by decide +kernel
private theorem hTR_v66_1 : triRankChunk 62 25 25 10 6 0 232775 = 236037 := by decide +kernel
private theorem hTR_v66 : triRankFastB 62 85 25 25 10 = 236037 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_v66_0]
  exact hTR_v66_1
private theorem hPK_v66_0 : pluckerChunk 85 25 25 10 110 5 13 cML_v66 rIL_v66 176 40 95 0 0 = (261744, 3098535) := by decide +kernel
private theorem hPK_v66_1 : pluckerChunk 85 25 25 10 110 5 13 cML_v66 rIL_v66 176 40 55 261744 3098535 = (483984, 11510855) := by decide +kernel
private theorem hPK_v66_2 : pluckerChunk 85 25 25 10 110 5 13 cML_v66 rIL_v66 176 40 15 483984 11510855 = (497680, 12435493) := by decide +kernel
private theorem hPK_v66_3 : pluckerChunk 85 25 25 10 110 5 13 cML_v66 rIL_v66 176 15 0 497680 12435493 = (497680, 12435493) := by decide +kernel
private theorem hPK_v66 : pluckerUGFast 85 25 25 10 110 5 = (497680, 12435493) := by
  apply pluckerUGFast_of_chunk hMF_v66 hsB_v66 hML_v66 hRL_v66
  rw [show 25 + 110 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_v66_0]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_v66_1]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_v66_2]
  exact hPK_v66_3

theorem entry66_3001 : proved 3001 3322 sheet66 := by
  change skewCheck 3001 3322 25000 8 ⟨62, 85, 25, 25, 10, 5, 97⟩ = true
  exact skewCheck_of_vals hTS_v66 hTR_v66 hPK_z66 hPK_v66 (by decide +kernel)

def sheet82 : Device := ⟨⟨50, 69, 18, 18, 5, 2, 132⟩, 25000, 5⟩

private def cML_z82 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 69, 74, 78, 81, 83]
private def rIL_z82 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem hMF_z82 : cFastB 18 18 5 87 18 18 = 84 := by decide +kernel
private theorem hsB_z82 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem hML_z82 : buildCMid 18 18 5 87 (nmin (69 + 1) 18) 0 = cML_z82 := by decide +kernel
private theorem hRL_z82 : buildRInf 5 84 200 1 = rIL_z82 := by decide +kernel
private theorem hPK_z82_0 : pluckerChunk 69 18 18 5 87 5 9 cML_z82 rIL_z82 84 40 65 0 0 = (111039, 1638493) := by decide +kernel
private theorem hPK_z82_1 : pluckerChunk 69 18 18 5 87 5 9 cML_z82 rIL_z82 84 40 25 111039 1638493 = (152729, 3330594) := by decide +kernel
private theorem hPK_z82_2 : pluckerChunk 69 18 18 5 87 5 9 cML_z82 rIL_z82 84 25 0 152729 3330594 = (152729, 3330594) := by decide +kernel
private theorem hPK_z82 : pluckerUGFast 69 18 18 5 87 5 = (152729, 3330594) := by
  apply pluckerUGFast_of_chunk hMF_z82 hsB_z82 hML_z82 hRL_z82
  rw [show 18 + 87 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_z82_0]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_z82_1]
  exact hPK_z82_2
private def cML_v82 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 69, 74, 78, 81, 83]
private def rIL_v82 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem hMF_v82 : cFastB 18 18 5 87 18 18 = 84 := by decide +kernel
private theorem hsB_v82 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem hML_v82 : buildCMid 18 18 5 87 (nmin (69 + 1) 18) 0 = cML_v82 := by decide +kernel
private theorem hRL_v82 : buildRInf 2 84 200 1 = rIL_v82 := by decide +kernel
private theorem hTS_v82 : triStatsFast 69 18 18 5 = (5124, 199031, 55181) := by decide +kernel
private theorem hTR_v82_0 : triRankChunk 50 18 18 5 70 0 0 = 76734 := by decide +kernel
private theorem hTR_v82 : triRankFastB 50 69 18 18 5 = 76734 := by
  apply triRankFastB_of_chunk
  exact hTR_v82_0
private theorem hPK_v82_0 : pluckerChunk 69 18 18 5 87 2 9 cML_v82 rIL_v82 84 40 65 0 0 = (120490, 1336794) := by decide +kernel
private theorem hPK_v82_1 : pluckerChunk 69 18 18 5 87 2 9 cML_v82 rIL_v82 84 40 25 120490 1336794 = (174940, 3379439) := by decide +kernel
private theorem hPK_v82_2 : pluckerChunk 69 18 18 5 87 2 9 cML_v82 rIL_v82 84 25 0 174940 3379439 = (174943, 3379644) := by decide +kernel
private theorem hPK_v82 : pluckerUGFast 69 18 18 5 87 2 = (174943, 3379644) := by
  apply pluckerUGFast_of_chunk hMF_v82 hsB_v82 hML_v82 hRL_v82
  rw [show 18 + 87 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_v82_0]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_v82_1]
  exact hPK_v82_2

theorem entry82_3201 : proved 3201 3322 sheet82 := by
  change skewCheck 3201 3322 25000 5 ⟨50, 69, 18, 18, 5, 2, 132⟩ = true
  exact skewCheck_of_vals hTS_v82 hTR_v82 hPK_z82 hPK_v82 (by decide +kernel)

def sheet98 : Device := ⟨⟨44, 60, 18, 18, 7, 1, 136⟩, 130, 0⟩

private def cML_z98 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_z98 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem hMF_z98 : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem hsB_z98 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem hML_z98 : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_z98 := by decide +kernel
private theorem hRL_z98 : buildRInf 0 96 200 1 = rIL_z98 := by decide +kernel
private theorem hPK_z98_0 : pluckerChunk 60 18 18 7 78 0 9 cML_z98 rIL_z98 96 40 56 0 0 = (120799, 904018) := by decide +kernel
private theorem hPK_z98_1 : pluckerChunk 60 18 18 7 78 0 9 cML_z98 rIL_z98 96 40 16 120799 904018 = (171250, 2463168) := by decide +kernel
private theorem hPK_z98_2 : pluckerChunk 60 18 18 7 78 0 9 cML_z98 rIL_z98 96 16 0 171250 2463168 = (171250, 2463168) := by decide +kernel
private theorem hPK_z98 : pluckerUGFast 60 18 18 7 78 0 = (171250, 2463168) := by
  apply pluckerUGFast_of_chunk hMF_z98 hsB_z98 hML_z98 hRL_z98
  rw [show 18 + 78 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_z98_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_z98_1]
  exact hPK_z98_2
private def cML_v98 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_v98 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem hMF_v98 : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem hsB_v98 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem hML_v98 : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_v98 := by decide +kernel
private theorem hRL_v98 : buildRInf 1 96 200 1 = rIL_v98 := by decide +kernel
private theorem hTS_v98 : triStatsFast 60 18 18 7 = (4992, 171400, 56384) := by decide +kernel
private theorem hTR_v98_0 : triRankChunk 44 18 18 7 61 0 0 = 65271 := by decide +kernel
private theorem hTR_v98 : triRankFastB 44 60 18 18 7 = 65271 := by
  apply triRankFastB_of_chunk
  exact hTR_v98_0
private theorem hPK_v98_0 : pluckerChunk 60 18 18 7 78 1 9 cML_v98 rIL_v98 96 40 56 0 0 = (115960, 1051757) := by decide +kernel
private theorem hPK_v98_1 : pluckerChunk 60 18 18 7 78 1 9 cML_v98 rIL_v98 96 40 16 115960 1051757 = (158976, 2454306) := by decide +kernel
private theorem hPK_v98_2 : pluckerChunk 60 18 18 7 78 1 9 cML_v98 rIL_v98 96 16 0 158976 2454306 = (158976, 2454306) := by decide +kernel
private theorem hPK_v98 : pluckerUGFast 60 18 18 7 78 1 = (158976, 2454306) := by
  apply pluckerUGFast_of_chunk hMF_v98 hsB_v98 hML_v98 hRL_v98
  rw [show 18 + 78 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_v98_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_v98_1]
  exact hPK_v98_2

theorem entry98_2031 : proved 2031 2600 sheet98 := by
  change skewCheck 2031 2600 130 0 ⟨44, 60, 18, 18, 7, 1, 136⟩ = true
  exact skewCheck_of_vals hTS_v98 hTR_v98 hPK_z98 hPK_v98 (by decide +kernel)

def sheet114 : Device := ⟨⟨34, 47, 13, 13, 5, 1, 192⟩, 181, 0⟩

private def cML_z114 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_z114 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_z114 : cFastB 13 13 5 60 13 13 = 54 := by decide +kernel
private theorem hsB_z114 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_z114 : buildCMid 13 13 5 60 (nmin (47 + 1) 13) 0 = cML_z114 := by decide +kernel
private theorem hRL_z114 : buildRInf 0 54 200 1 = rIL_z114 := by decide +kernel
private theorem hPK_z114_0 : pluckerChunk 47 13 13 5 60 0 7 cML_z114 rIL_z114 54 40 33 0 0 = (52564, 475187) := by decide +kernel
private theorem hPK_z114_1 : pluckerChunk 47 13 13 5 60 0 7 cML_z114 rIL_z114 54 33 0 52564 475187 = (59648, 696734) := by decide +kernel
private theorem hPK_z114 : pluckerUGFast 47 13 13 5 60 0 = (59648, 696734) := by
  apply pluckerUGFast_of_chunk hMF_z114 hsB_z114 hML_z114 hRL_z114
  rw [show 13 + 60 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_z114_0]
  exact hPK_z114_1
private def cML_v114 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_v114 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem hMF_v114 : cFastB 13 13 5 60 13 13 = 54 := by decide +kernel
private theorem hsB_v114 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_v114 : buildCMid 13 13 5 60 (nmin (47 + 1) 13) 0 = cML_v114 := by decide +kernel
private theorem hRL_v114 : buildRInf 1 54 200 1 = rIL_v114 := by decide +kernel
private theorem hTS_v114 : triStatsFast 47 13 13 5 = (2241, 59688, 18199) := by decide +kernel
private theorem hTR_v114_0 : triRankChunk 34 13 13 5 48 0 0 = 22665 := by decide +kernel
private theorem hTR_v114 : triRankFastB 34 47 13 13 5 = 22665 := by
  apply triRankFastB_of_chunk
  exact hTR_v114_0
private theorem hPK_v114_0 : pluckerChunk 47 13 13 5 60 1 7 cML_v114 rIL_v114 54 40 33 0 0 = (49296, 522131) := by decide +kernel
private theorem hPK_v114_1 : pluckerChunk 47 13 13 5 60 1 7 cML_v114 rIL_v114 54 33 0 49296 522131 = (54489, 693045) := by decide +kernel
private theorem hPK_v114 : pluckerUGFast 47 13 13 5 60 1 = (54489, 693045) := by
  apply pluckerUGFast_of_chunk hMF_v114 hsB_v114 hML_v114 hRL_v114
  rw [show 13 + 60 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_v114_0]
  exact hPK_v114_1

theorem entry114_2601 : proved 2601 2900 sheet114 := by
  change skewCheck 2601 2900 181 0 ⟨34, 47, 13, 13, 5, 1, 192⟩ = true
  exact skewCheck_of_vals hTS_v114 hTR_v114 hPK_z114 hPK_v114 (by decide +kernel)


end Koala7039.Projection.Cases
