import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats189_59_59_25 : triStatsFast 189 59 59 25 = (146055, 15884505, 5520840) := by decide +kernel

private theorem shapeRank139_189_59_59_25_0 : triRankChunk 139 59 59 25 70 120 0 = 484653 := by decide +kernel
private theorem shapeRank139_189_59_59_25_1 : triRankChunk 139 59 59 25 70 50 484653 = 3982401 := by decide +kernel
private theorem shapeRank139_189_59_59_25_2 : triRankChunk 139 59 59 25 50 0 3982401 = 5929596 := by decide +kernel
theorem shapeRank139_189_59_59_25 : triRankFastB 139 189 59 59 25 = 5929596 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 70 + 120 by decide, triRankChunk_add, Nat.zero_add, shapeRank139_189_59_59_25_0]
  rw [show 120 = 70 + 50 by decide, triRankChunk_add, Nat.zero_add, shapeRank139_189_59_59_25_1]
  exact shapeRank139_189_59_59_25_2

private def cML_shapeUG189_59_59_25_16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 610, 634, 657, 679, 700, 720, 739, 757, 774, 790, 805, 819, 832, 844, 855, 865, 874, 882, 889, 895, 900, 904, 907, 909]
private def rIL_shapeUG189_59_59_25_16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888]
private theorem cMF_shapeUG189_59_59_25_16 : cFastB 59 59 25 248 59 59 = 910 := by decide +kernel
private theorem root_shapeUG189_59_59_25_16 : Nat.sqrt 910 = 30 := by decide +kernel
private theorem cm_shapeUG189_59_59_25_16 : buildCMid 59 59 25 248 (nmin (189 + 1) 59) 0 = cML_shapeUG189_59_59_25_16 := by decide +kernel
private theorem rl_shapeUG189_59_59_25_16 : buildRInf 16 910 200 1 = rIL_shapeUG189_59_59_25_16 := by decide +kernel
private theorem shapeUG189_59_59_25_16_0 : pluckerChunk 189 59 59 25 248 16 30 cML_shapeUG189_59_59_25_16 rIL_shapeUG189_59_59_25_16 910 26 281 0 0 = (279874, 5270334) := by decide +kernel
private theorem shapeUG189_59_59_25_16_1 : pluckerChunk 189 59 59 25 248 16 30 cML_shapeUG189_59_59_25_16 rIL_shapeUG189_59_59_25_16 910 26 255 279874 5270334 = (1912518, 40246359) := by decide +kernel
private theorem shapeUG189_59_59_25_16_2 : pluckerChunk 189 59 59 25 248 16 30 cML_shapeUG189_59_59_25_16 rIL_shapeUG189_59_59_25_16 910 26 229 1912518 40246359 = (4926034, 129348491) := by decide +kernel
private theorem shapeUG189_59_59_25_16_3 : pluckerChunk 189 59 59 25 248 16 30 cML_shapeUG189_59_59_25_16 rIL_shapeUG189_59_59_25_16 910 26 203 4926034 129348491 = (7452673, 264498126) := by decide +kernel
private theorem shapeUG189_59_59_25_16_4 : pluckerChunk 189 59 59 25 248 16 30 cML_shapeUG189_59_59_25_16 rIL_shapeUG189_59_59_25_16 910 26 177 7452673 264498126 = (9364167, 416305067) := by decide +kernel
private theorem shapeUG189_59_59_25_16_5 : pluckerChunk 189 59 59 25 248 16 30 cML_shapeUG189_59_59_25_16 rIL_shapeUG189_59_59_25_16 910 26 151 9364167 416305067 = (10660501, 552782356) := by decide +kernel
private theorem shapeUG189_59_59_25_16_6 : pluckerChunk 189 59 59 25 248 16 30 cML_shapeUG189_59_59_25_16 rIL_shapeUG189_59_59_25_16 910 26 125 10660501 552782356 = (11342085, 641994935) := by decide +kernel
private theorem shapeUG189_59_59_25_16_7 : pluckerChunk 189 59 59 25 248 16 30 cML_shapeUG189_59_59_25_16 rIL_shapeUG189_59_59_25_16 910 26 99 11342085 641994935 = (11496633, 666025752) := by decide +kernel
private theorem shapeUG189_59_59_25_16_8 : pluckerChunk 189 59 59 25 248 16 30 cML_shapeUG189_59_59_25_16 rIL_shapeUG189_59_59_25_16 910 26 73 11496633 666025752 = (11497209, 666130438) := by decide +kernel
private theorem shapeUG189_59_59_25_16_9 : pluckerChunk 189 59 59 25 248 16 30 cML_shapeUG189_59_59_25_16 rIL_shapeUG189_59_59_25_16 910 26 47 11497209 666130438 = (11497209, 666130438) := by decide +kernel
private theorem shapeUG189_59_59_25_16_10 : pluckerChunk 189 59 59 25 248 16 30 cML_shapeUG189_59_59_25_16 rIL_shapeUG189_59_59_25_16 910 26 21 11497209 666130438 = (11497209, 666130438) := by decide +kernel
private theorem shapeUG189_59_59_25_16_11 : pluckerChunk 189 59 59 25 248 16 30 cML_shapeUG189_59_59_25_16 rIL_shapeUG189_59_59_25_16 910 21 0 11497209 666130438 = (11497209, 666130438) := by decide +kernel
theorem shapeUG189_59_59_25_16 : pluckerUGFast 189 59 59 25 248 16 = (11497209, 666130438) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG189_59_59_25_16 root_shapeUG189_59_59_25_16 cm_shapeUG189_59_59_25_16 rl_shapeUG189_59_59_25_16
  rw [show 59 + 248 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, shapeUG189_59_59_25_16_0]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, shapeUG189_59_59_25_16_1]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, shapeUG189_59_59_25_16_2]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, shapeUG189_59_59_25_16_3]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, shapeUG189_59_59_25_16_4]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, shapeUG189_59_59_25_16_5]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, shapeUG189_59_59_25_16_6]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, shapeUG189_59_59_25_16_7]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, shapeUG189_59_59_25_16_8]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, shapeUG189_59_59_25_16_9]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, shapeUG189_59_59_25_16_10]
  exact shapeUG189_59_59_25_16_11

private def cML_shapeUG189_59_59_25_39 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 610, 634, 657, 679, 700, 720, 739, 757, 774, 790, 805, 819, 832, 844, 855, 865, 874, 882, 889, 895, 900, 904, 907, 909]
private def rIL_shapeUG189_59_59_25_39 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_shapeUG189_59_59_25_39 : cFastB 59 59 25 248 59 59 = 910 := by decide +kernel
private theorem root_shapeUG189_59_59_25_39 : Nat.sqrt 910 = 30 := by decide +kernel
private theorem cm_shapeUG189_59_59_25_39 : buildCMid 59 59 25 248 (nmin (189 + 1) 59) 0 = cML_shapeUG189_59_59_25_39 := by decide +kernel
private theorem rl_shapeUG189_59_59_25_39 : buildRInf 39 910 200 1 = rIL_shapeUG189_59_59_25_39 := by decide +kernel
private theorem shapeUG189_59_59_25_39_0 : pluckerChunk 189 59 59 25 248 39 30 cML_shapeUG189_59_59_25_39 rIL_shapeUG189_59_59_25_39 910 26 281 0 0 = (240107, 10044628) := by decide +kernel
private theorem shapeUG189_59_59_25_39_1 : pluckerChunk 189 59 59 25 248 39 30 cML_shapeUG189_59_59_25_39 rIL_shapeUG189_59_59_25_39 910 26 255 240107 10044628 = (1619199, 71337138) := by decide +kernel
private theorem shapeUG189_59_59_25_39_2 : pluckerChunk 189 59 59 25 248 39 30 cML_shapeUG189_59_59_25_39 rIL_shapeUG189_59_59_25_39 910 26 229 1619199 71337138 = (4087120, 202988336) := by decide +kernel
private theorem shapeUG189_59_59_25_39_3 : pluckerChunk 189 59 59 25 248 39 30 cML_shapeUG189_59_59_25_39 rIL_shapeUG189_59_59_25_39 910 26 203 4087120 202988336 = (6032362, 355009075) := by decide +kernel
private theorem shapeUG189_59_59_25_39_4 : pluckerChunk 189 59 59 25 248 39 30 cML_shapeUG189_59_59_25_39 rIL_shapeUG189_59_59_25_39 910 26 177 6032362 355009075 = (7362444, 493455058) := by decide +kernel
private theorem shapeUG189_59_59_25_39_5 : pluckerChunk 189 59 59 25 248 39 30 cML_shapeUG189_59_59_25_39 rIL_shapeUG189_59_59_25_39 910 26 151 7362444 493455058 = (8077447, 586346342) := by decide +kernel
private theorem shapeUG189_59_59_25_39_6 : pluckerChunk 189 59 59 25 248 39 30 cML_shapeUG189_59_59_25_39 rIL_shapeUG189_59_59_25_39 910 26 125 8077447 586346342 = (8242664, 611929942) := by decide +kernel
private theorem shapeUG189_59_59_25_39_7 : pluckerChunk 189 59 59 25 248 39 30 cML_shapeUG189_59_59_25_39 rIL_shapeUG189_59_59_25_39 910 26 99 8242664 611929942 = (8242843, 611962827) := by decide +kernel
private theorem shapeUG189_59_59_25_39_8 : pluckerChunk 189 59 59 25 248 39 30 cML_shapeUG189_59_59_25_39 rIL_shapeUG189_59_59_25_39 910 26 73 8242843 611962827 = (8242843, 611962827) := by decide +kernel
private theorem shapeUG189_59_59_25_39_9 : pluckerChunk 189 59 59 25 248 39 30 cML_shapeUG189_59_59_25_39 rIL_shapeUG189_59_59_25_39 910 26 47 8242843 611962827 = (8242843, 611962827) := by decide +kernel
private theorem shapeUG189_59_59_25_39_10 : pluckerChunk 189 59 59 25 248 39 30 cML_shapeUG189_59_59_25_39 rIL_shapeUG189_59_59_25_39 910 26 21 8242843 611962827 = (8242843, 611962827) := by decide +kernel
private theorem shapeUG189_59_59_25_39_11 : pluckerChunk 189 59 59 25 248 39 30 cML_shapeUG189_59_59_25_39 rIL_shapeUG189_59_59_25_39 910 21 0 8242843 611962827 = (8242843, 611962827) := by decide +kernel
theorem shapeUG189_59_59_25_39 : pluckerUGFast 189 59 59 25 248 39 = (8242843, 611962827) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG189_59_59_25_39 root_shapeUG189_59_59_25_39 cm_shapeUG189_59_59_25_39 rl_shapeUG189_59_59_25_39
  rw [show 59 + 248 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, shapeUG189_59_59_25_39_0]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, shapeUG189_59_59_25_39_1]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, shapeUG189_59_59_25_39_2]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, shapeUG189_59_59_25_39_3]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, shapeUG189_59_59_25_39_4]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, shapeUG189_59_59_25_39_5]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, shapeUG189_59_59_25_39_6]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, shapeUG189_59_59_25_39_7]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, shapeUG189_59_59_25_39_8]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, shapeUG189_59_59_25_39_9]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, shapeUG189_59_59_25_39_10]
  exact shapeUG189_59_59_25_39_11

end Koala7000.MiddleBanks
