import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats198_61_61_25 : triStatsFast 198 61 61 25 = (162097, 18437692, 6313528) := by decide +kernel

private theorem shapeRank145_198_61_61_25_0 : triRankChunk 145 61 61 25 70 129 0 = 465563 := by decide +kernel
private theorem shapeRank145_198_61_61_25_1 : triRankChunk 145 61 61 25 70 59 465563 = 3996155 := by decide +kernel
private theorem shapeRank145_198_61_61_25_2 : triRankChunk 145 61 61 25 59 0 3996155 = 6840651 := by decide +kernel
theorem shapeRank145_198_61_61_25 : triRankFastB 145 198 61 61 25 = 6840651 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, shapeRank145_198_61_61_25_0]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, shapeRank145_198_61_61_25_1]
  exact shapeRank145_198_61_61_25_2

private def cML_shapeUG198_61_61_25_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 611, 637, 662, 686, 709, 731, 752, 772, 791, 809, 826, 842, 857, 871, 884, 896, 907, 917, 926, 934, 941, 947, 952, 956, 959, 961]
private def rIL_shapeUG198_61_61_25_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956]
private theorem cMF_shapeUG198_61_61_25_12 : cFastB 61 61 25 259 61 61 = 962 := by decide +kernel
private theorem root_shapeUG198_61_61_25_12 : Nat.sqrt 962 = 31 := by decide +kernel
private theorem cm_shapeUG198_61_61_25_12 : buildCMid 61 61 25 259 (nmin (198 + 1) 61) 0 = cML_shapeUG198_61_61_25_12 := by decide +kernel
private theorem rl_shapeUG198_61_61_25_12 : buildRInf 12 962 200 1 = rIL_shapeUG198_61_61_25_12 := by decide +kernel
private theorem shapeUG198_61_61_25_12_0 : pluckerChunk 198 61 61 25 259 12 31 cML_shapeUG198_61_61_25_12 rIL_shapeUG198_61_61_25_12 962 26 294 0 0 = (302351, 4483807) := by decide +kernel
private theorem shapeUG198_61_61_25_12_1 : pluckerChunk 198 61 61 25 259 12 31 cML_shapeUG198_61_61_25_12 rIL_shapeUG198_61_61_25_12 962 26 268 302351 4483807 = (2078307, 35409669) := by decide +kernel
private theorem shapeUG198_61_61_25_12_2 : pluckerChunk 198 61 61 25 259 12 31 cML_shapeUG198_61_61_25_12 rIL_shapeUG198_61_61_25_12 962 26 242 2078307 35409669 = (5538974, 119106260) := by decide +kernel
private theorem shapeUG198_61_61_25_12_3 : pluckerChunk 198 61 61 25 259 12 31 cML_shapeUG198_61_61_25_12 rIL_shapeUG198_61_61_25_12 962 26 216 5538974 119106260 = (8595413, 259871105) := by decide +kernel
private theorem shapeUG198_61_61_25_12_4 : pluckerChunk 198 61 61 25 259 12 31 cML_shapeUG198_61_61_25_12 rIL_shapeUG198_61_61_25_12 962 26 190 8595413 259871105 = (11003273, 432986190) := by decide +kernel
private theorem shapeUG198_61_61_25_12_5 : pluckerChunk 198 61 61 25 259 12 31 cML_shapeUG198_61_61_25_12 rIL_shapeUG198_61_61_25_12 962 26 164 11003273 432986190 = (12760821, 604824311) := by decide +kernel
private theorem shapeUG198_61_61_25_12_6 : pluckerChunk 198 61 61 25 259 12 31 cML_shapeUG198_61_61_25_12 rIL_shapeUG198_61_61_25_12 962 26 138 12760821 604824311 = (13868057, 741569244) := by decide +kernel
private theorem shapeUG198_61_61_25_12_7 : pluckerChunk 198 61 61 25 259 12 31 cML_shapeUG198_61_61_25_12 rIL_shapeUG198_61_61_25_12 962 26 112 13868057 741569244 = (14339292, 811637305) := by decide +kernel
private theorem shapeUG198_61_61_25_12_8 : pluckerChunk 198 61 61 25 259 12 31 cML_shapeUG198_61_61_25_12 rIL_shapeUG198_61_61_25_12 962 26 86 14339292 811637305 = (14397009, 821583217) := by decide +kernel
private theorem shapeUG198_61_61_25_12_9 : pluckerChunk 198 61 61 25 259 12 31 cML_shapeUG198_61_61_25_12 rIL_shapeUG198_61_61_25_12 962 26 60 14397009 821583217 = (14397009, 821583217) := by decide +kernel
private theorem shapeUG198_61_61_25_12_10 : pluckerChunk 198 61 61 25 259 12 31 cML_shapeUG198_61_61_25_12 rIL_shapeUG198_61_61_25_12 962 26 34 14397009 821583217 = (14397009, 821583217) := by decide +kernel
private theorem shapeUG198_61_61_25_12_11 : pluckerChunk 198 61 61 25 259 12 31 cML_shapeUG198_61_61_25_12 rIL_shapeUG198_61_61_25_12 962 26 8 14397009 821583217 = (14397009, 821583217) := by decide +kernel
private theorem shapeUG198_61_61_25_12_12 : pluckerChunk 198 61 61 25 259 12 31 cML_shapeUG198_61_61_25_12 rIL_shapeUG198_61_61_25_12 962 8 0 14397009 821583217 = (14397009, 821583217) := by decide +kernel
theorem shapeUG198_61_61_25_12 : pluckerUGFast 198 61 61 25 259 12 = (14397009, 821583217) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG198_61_61_25_12 root_shapeUG198_61_61_25_12 cm_shapeUG198_61_61_25_12 rl_shapeUG198_61_61_25_12
  rw [show 61 + 259 = 26 + 294 by decide, pluckerChunk_add, Nat.zero_add, shapeUG198_61_61_25_12_0]
  rw [show 294 = 26 + 268 by decide, pluckerChunk_add, Nat.zero_add, shapeUG198_61_61_25_12_1]
  rw [show 268 = 26 + 242 by decide, pluckerChunk_add, Nat.zero_add, shapeUG198_61_61_25_12_2]
  rw [show 242 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, shapeUG198_61_61_25_12_3]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, shapeUG198_61_61_25_12_4]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, shapeUG198_61_61_25_12_5]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, shapeUG198_61_61_25_12_6]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, shapeUG198_61_61_25_12_7]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, shapeUG198_61_61_25_12_8]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, shapeUG198_61_61_25_12_9]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, shapeUG198_61_61_25_12_10]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, shapeUG198_61_61_25_12_11]
  exact shapeUG198_61_61_25_12_12

private def cML_shapeUG198_61_61_25_47 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 611, 637, 662, 686, 709, 731, 752, 772, 791, 809, 826, 842, 857, 871, 884, 896, 907, 917, 926, 934, 941, 947, 952, 956, 959, 961]
private def rIL_shapeUG198_61_61_25_47 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_shapeUG198_61_61_25_47 : cFastB 61 61 25 259 61 61 = 962 := by decide +kernel
private theorem root_shapeUG198_61_61_25_47 : Nat.sqrt 962 = 31 := by decide +kernel
private theorem cm_shapeUG198_61_61_25_47 : buildCMid 61 61 25 259 (nmin (198 + 1) 61) 0 = cML_shapeUG198_61_61_25_47 := by decide +kernel
private theorem rl_shapeUG198_61_61_25_47 : buildRInf 47 962 200 1 = rIL_shapeUG198_61_61_25_47 := by decide +kernel
private theorem shapeUG198_61_61_25_47_0 : pluckerChunk 198 61 61 25 259 47 31 cML_shapeUG198_61_61_25_47 rIL_shapeUG198_61_61_25_47 962 26 294 0 0 = (241836, 12051612) := by decide +kernel
private theorem shapeUG198_61_61_25_47_1 : pluckerChunk 198 61 61 25 259 47 31 cML_shapeUG198_61_61_25_47 rIL_shapeUG198_61_61_25_47 962 26 268 241836 12051612 = (1631952, 84953499) := by decide +kernel
private theorem shapeUG198_61_61_25_47_2 : pluckerChunk 198 61 61 25 259 47 31 cML_shapeUG198_61_61_25_47 rIL_shapeUG198_61_61_25_47 962 26 242 1631952 84953499 = (4229632, 241757047) := by decide +kernel
private theorem shapeUG198_61_61_25_47_3 : pluckerChunk 198 61 61 25 259 47 31 cML_shapeUG198_61_61_25_47 rIL_shapeUG198_61_61_25_47 962 26 216 4229632 241757047 = (6327416, 419118270) := by decide +kernel
private theorem shapeUG198_61_61_25_47_4 : pluckerChunk 198 61 61 25 259 47 31 cML_shapeUG198_61_61_25_47 rIL_shapeUG198_61_61_25_47 962 26 190 6327416 419118270 = (7774888, 579078577) := by decide +kernel
private theorem shapeUG198_61_61_25_47_5 : pluckerChunk 198 61 61 25 259 47 31 cML_shapeUG198_61_61_25_47 rIL_shapeUG198_61_61_25_47 962 26 164 7774888 579078577 = (8572087, 687824591) := by decide +kernel
private theorem shapeUG198_61_61_25_47_6 : pluckerChunk 198 61 61 25 259 47 31 cML_shapeUG198_61_61_25_47 rIL_shapeUG198_61_61_25_47 962 26 138 8572087 687824591 = (8776616, 720897081) := by decide +kernel
private theorem shapeUG198_61_61_25_47_7 : pluckerChunk 198 61 61 25 259 47 31 cML_shapeUG198_61_61_25_47 rIL_shapeUG198_61_61_25_47 962 26 112 8776616 720897081 = (8777557, 721075296) := by decide +kernel
private theorem shapeUG198_61_61_25_47_8 : pluckerChunk 198 61 61 25 259 47 31 cML_shapeUG198_61_61_25_47 rIL_shapeUG198_61_61_25_47 962 26 86 8777557 721075296 = (8777557, 721075296) := by decide +kernel
private theorem shapeUG198_61_61_25_47_9 : pluckerChunk 198 61 61 25 259 47 31 cML_shapeUG198_61_61_25_47 rIL_shapeUG198_61_61_25_47 962 26 60 8777557 721075296 = (8777557, 721075296) := by decide +kernel
private theorem shapeUG198_61_61_25_47_10 : pluckerChunk 198 61 61 25 259 47 31 cML_shapeUG198_61_61_25_47 rIL_shapeUG198_61_61_25_47 962 26 34 8777557 721075296 = (8777557, 721075296) := by decide +kernel
private theorem shapeUG198_61_61_25_47_11 : pluckerChunk 198 61 61 25 259 47 31 cML_shapeUG198_61_61_25_47 rIL_shapeUG198_61_61_25_47 962 26 8 8777557 721075296 = (8777557, 721075296) := by decide +kernel
private theorem shapeUG198_61_61_25_47_12 : pluckerChunk 198 61 61 25 259 47 31 cML_shapeUG198_61_61_25_47 rIL_shapeUG198_61_61_25_47 962 8 0 8777557 721075296 = (8777557, 721075296) := by decide +kernel
theorem shapeUG198_61_61_25_47 : pluckerUGFast 198 61 61 25 259 47 = (8777557, 721075296) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG198_61_61_25_47 root_shapeUG198_61_61_25_47 cm_shapeUG198_61_61_25_47 rl_shapeUG198_61_61_25_47
  rw [show 61 + 259 = 26 + 294 by decide, pluckerChunk_add, Nat.zero_add, shapeUG198_61_61_25_47_0]
  rw [show 294 = 26 + 268 by decide, pluckerChunk_add, Nat.zero_add, shapeUG198_61_61_25_47_1]
  rw [show 268 = 26 + 242 by decide, pluckerChunk_add, Nat.zero_add, shapeUG198_61_61_25_47_2]
  rw [show 242 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, shapeUG198_61_61_25_47_3]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, shapeUG198_61_61_25_47_4]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, shapeUG198_61_61_25_47_5]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, shapeUG198_61_61_25_47_6]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, shapeUG198_61_61_25_47_7]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, shapeUG198_61_61_25_47_8]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, shapeUG198_61_61_25_47_9]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, shapeUG198_61_61_25_47_10]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, shapeUG198_61_61_25_47_11]
  exact shapeUG198_61_61_25_47_12

end Koala7000.MiddleBanks
