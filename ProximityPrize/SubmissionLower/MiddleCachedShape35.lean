import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats211_67_67_32 : triStatsFast 211 67 67 32 = (212058, 25806132, 9192810) := by decide +kernel

private theorem shapeRank155_211_67_67_32_0 : triRankChunk 155 67 67 32 70 142 0 = 567695 := by decide +kernel
private theorem shapeRank155_211_67_67_32_1 : triRankChunk 155 67 67 32 70 72 567695 = 4729565 := by decide +kernel
private theorem shapeRank155_211_67_67_32_2 : triRankChunk 155 67 67 32 70 2 4729565 = 9546486 := by decide +kernel
private theorem shapeRank155_211_67_67_32_3 : triRankChunk 155 67 67 32 2 0 9546486 = 9547103 := by decide +kernel
theorem shapeRank155_211_67_67_32 : triRankFastB 155 211 67 67 32 = 9547103 := by
  apply triRankFastB_of_chunk
  rw [show 211 + 1 = 70 + 142 by decide, triRankChunk_add, Nat.zero_add, shapeRank155_211_67_67_32_0]
  rw [show 142 = 70 + 72 by decide, triRankChunk_add, Nat.zero_add, shapeRank155_211_67_67_32_1]
  rw [show 72 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, shapeRank155_211_67_67_32_2]
  exact shapeRank155_211_67_67_32_3

private def cML_shapeUG211_67_67_32_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 692, 723, 753, 782, 810, 837, 863, 888, 912, 935, 957, 978, 998, 1017, 1035, 1052, 1068, 1083, 1097, 1110, 1122, 1133, 1143, 1152, 1160, 1167, 1173, 1178, 1182, 1185, 1187]
private def rIL_shapeUG211_67_67_32_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160]
private theorem cMF_shapeUG211_67_67_32_4 : cFastB 67 67 32 278 67 67 = 1188 := by decide +kernel
private theorem root_shapeUG211_67_67_32_4 : Nat.sqrt 1188 = 34 := by decide +kernel
private theorem cm_shapeUG211_67_67_32_4 : buildCMid 67 67 32 278 (nmin (211 + 1) 67) 0 = cML_shapeUG211_67_67_32_4 := by decide +kernel
private theorem rl_shapeUG211_67_67_32_4 : buildRInf 4 1188 200 1 = rIL_shapeUG211_67_67_32_4 := by decide +kernel
private theorem shapeUG211_67_67_32_4_0 : pluckerChunk 211 67 67 32 278 4 34 cML_shapeUG211_67_67_32_4 rIL_shapeUG211_67_67_32_4 1188 26 319 0 0 = (338660, 2312400) := by decide +kernel
private theorem shapeUG211_67_67_32_4_1 : pluckerChunk 211 67 67 32 278 4 34 cML_shapeUG211_67_67_32_4 rIL_shapeUG211_67_67_32_4 1188 26 293 338660 2312400 = (2346120, 21185403) := by decide +kernel
private theorem shapeUG211_67_67_32_4_2 : pluckerChunk 211 67 67 32 278 4 34 cML_shapeUG211_67_67_32_4 rIL_shapeUG211_67_67_32_4 1188 26 267 2346120 21185403 = (6881703, 81006541) := by decide +kernel
private theorem shapeUG211_67_67_32_4_3 : pluckerChunk 211 67 67 32 278 4 34 cML_shapeUG211_67_67_32_4 rIL_shapeUG211_67_67_32_4 1188 26 241 6881703 81006541 = (11562089, 206582733) := by decide +kernel
private theorem shapeUG211_67_67_32_4_4 : pluckerChunk 211 67 67 32 278 4 34 cML_shapeUG211_67_67_32_4 rIL_shapeUG211_67_67_32_4 1188 26 215 11562089 206582733 = (15527809, 403102998) := by decide +kernel
private theorem shapeUG211_67_67_32_4_5 : pluckerChunk 211 67 67 32 278 4 34 cML_shapeUG211_67_67_32_4 rIL_shapeUG211_67_67_32_4 1188 26 189 15527809 403102998 = (18694635, 641352828) := by decide +kernel
private theorem shapeUG211_67_67_32_4_6 : pluckerChunk 211 67 67 32 278 4 34 cML_shapeUG211_67_67_32_4 rIL_shapeUG211_67_67_32_4 1188 26 163 18694635 641352828 = (21058373, 880046114) := by decide +kernel
private theorem shapeUG211_67_67_32_4_7 : pluckerChunk 211 67 67 32 278 4 34 cML_shapeUG211_67_67_32_4 rIL_shapeUG211_67_67_32_4 1188 26 137 21058373 880046114 = (22619023, 1077422280) := by decide +kernel
private theorem shapeUG211_67_67_32_4_8 : pluckerChunk 211 67 67 32 278 4 34 cML_shapeUG211_67_67_32_4 rIL_shapeUG211_67_67_32_4 1188 26 111 22619023 1077422280 = (23399174, 1195436868) := by decide +kernel
private theorem shapeUG211_67_67_32_4_9 : pluckerChunk 211 67 67 32 278 4 34 cML_shapeUG211_67_67_32_4 rIL_shapeUG211_67_67_32_4 1188 26 85 23399174 1195436868 = (23593914, 1229560419) := by decide +kernel
private theorem shapeUG211_67_67_32_4_10 : pluckerChunk 211 67 67 32 278 4 34 cML_shapeUG211_67_67_32_4 rIL_shapeUG211_67_67_32_4 1188 26 59 23593914 1229560419 = (23596578, 1230092580) := by decide +kernel
private theorem shapeUG211_67_67_32_4_11 : pluckerChunk 211 67 67 32 278 4 34 cML_shapeUG211_67_67_32_4 rIL_shapeUG211_67_67_32_4 1188 26 33 23596578 1230092580 = (23596578, 1230092580) := by decide +kernel
private theorem shapeUG211_67_67_32_4_12 : pluckerChunk 211 67 67 32 278 4 34 cML_shapeUG211_67_67_32_4 rIL_shapeUG211_67_67_32_4 1188 26 7 23596578 1230092580 = (23596578, 1230092580) := by decide +kernel
private theorem shapeUG211_67_67_32_4_13 : pluckerChunk 211 67 67 32 278 4 34 cML_shapeUG211_67_67_32_4 rIL_shapeUG211_67_67_32_4 1188 7 0 23596578 1230092580 = (23596578, 1230092580) := by decide +kernel
theorem shapeUG211_67_67_32_4 : pluckerUGFast 211 67 67 32 278 4 = (23596578, 1230092580) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG211_67_67_32_4 root_shapeUG211_67_67_32_4 cm_shapeUG211_67_67_32_4 rl_shapeUG211_67_67_32_4
  rw [show 67 + 278 = 26 + 319 by decide, pluckerChunk_add, Nat.zero_add, shapeUG211_67_67_32_4_0]
  rw [show 319 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, shapeUG211_67_67_32_4_1]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, shapeUG211_67_67_32_4_2]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, shapeUG211_67_67_32_4_3]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, shapeUG211_67_67_32_4_4]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, shapeUG211_67_67_32_4_5]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, shapeUG211_67_67_32_4_6]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, shapeUG211_67_67_32_4_7]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, shapeUG211_67_67_32_4_8]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, shapeUG211_67_67_32_4_9]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, shapeUG211_67_67_32_4_10]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, shapeUG211_67_67_32_4_11]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, shapeUG211_67_67_32_4_12]
  exact shapeUG211_67_67_32_4_13

end Koala7000.MiddleBanks
