import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats209_68_68_32 : triStatsFast 209 68 68 32 = (214896, 25984915, 9441718) := by decide +kernel

private theorem shapeRank154_209_68_68_32_0 : triRankChunk 154 68 68 32 70 140 0 = 621366 := by decide +kernel
private theorem shapeRank154_209_68_68_32_1 : triRankChunk 154 68 68 32 70 70 621366 = 4980843 := by decide +kernel
private theorem shapeRank154_209_68_68_32_2 : triRankChunk 154 68 68 32 70 0 4980843 = 9611282 := by decide +kernel
theorem shapeRank154_209_68_68_32 : triRankFastB 154 209 68 68 32 = 9611282 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 70 + 140 by decide, triRankChunk_add, Nat.zero_add, shapeRank154_209_68_68_32_0]
  rw [show 140 = 70 + 70 by decide, triRankChunk_add, Nat.zero_add, shapeRank154_209_68_68_32_1]
  exact shapeRank154_209_68_68_32_2

private def cML_shapeUG209_68_68_32_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 725, 756, 786, 815, 843, 870, 896, 921, 945, 968, 990, 1011, 1031, 1050, 1068, 1085, 1101, 1116, 1130, 1143, 1155, 1166, 1176, 1185, 1193, 1200, 1206, 1211, 1215, 1218, 1220]
private def rIL_shapeUG209_68_68_32_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187]
private theorem cMF_shapeUG209_68_68_32_1 : cFastB 68 68 32 277 68 68 = 1221 := by decide +kernel
private theorem root_shapeUG209_68_68_32_1 : Nat.sqrt 1221 = 34 := by decide +kernel
private theorem cm_shapeUG209_68_68_32_1 : buildCMid 68 68 32 277 (nmin (209 + 1) 68) 0 = cML_shapeUG209_68_68_32_1 := by decide +kernel
private theorem rl_shapeUG209_68_68_32_1 : buildRInf 1 1221 200 1 = rIL_shapeUG209_68_68_32_1 := by decide +kernel
private theorem shapeUG209_68_68_32_1_0 : pluckerChunk 209 68 68 32 277 1 34 cML_shapeUG209_68_68_32_1 rIL_shapeUG209_68_68_32_1 1221 26 319 0 0 = (340389, 1303014) := by decide +kernel
private theorem shapeUG209_68_68_32_1_1 : pluckerChunk 209 68 68 32 277 1 34 cML_shapeUG209_68_68_32_1 rIL_shapeUG209_68_68_32_1 1221 26 293 340389 1303014 = (2358873, 14223174) := by decide +kernel
private theorem shapeUG209_68_68_32_1_2 : pluckerChunk 209 68 68 32 277 1 34 cML_shapeUG209_68_68_32_1 rIL_shapeUG209_68_68_32_1 1221 26 267 2358873 14223174 = (6979739, 59846380) := by decide +kernel
private theorem shapeUG209_68_68_32_1_3 : pluckerChunk 209 68 68 32 277 1 34 cML_shapeUG209_68_68_32_1 rIL_shapeUG209_68_68_32_1 1221 26 241 6979739 59846380 = (11900072, 163116577) := by decide +kernel
private theorem shapeUG209_68_68_32_1_4 : pluckerChunk 209 68 68 32 277 1 34 cML_shapeUG209_68_68_32_1 rIL_shapeUG209_68_68_32_1 1221 26 215 11900072 163116577 = (16160861, 338854330) := by decide +kernel
private theorem shapeUG209_68_68_32_1_5 : pluckerChunk 209 68 68 32 277 1 34 cML_shapeUG209_68_68_32_1 rIL_shapeUG209_68_68_32_1 1221 26 189 16160861 338854330 = (19613591, 568223197) := by decide +kernel
private theorem shapeUG209_68_68_32_1_6 : pluckerChunk 209 68 68 32 277 1 34 cML_shapeUG209_68_68_32_1 rIL_shapeUG209_68_68_32_1 1221 26 163 19613591 568223197 = (22240930, 810403850) := by decide +kernel
private theorem shapeUG209_68_68_32_1_7 : pluckerChunk 209 68 68 32 277 1 34 cML_shapeUG209_68_68_32_1 rIL_shapeUG209_68_68_32_1 1221 26 137 22240930 810403850 = (24042873, 1022476139) := by decide +kernel
private theorem shapeUG209_68_68_32_1_8 : pluckerChunk 209 68 68 32 277 1 34 cML_shapeUG209_68_68_32_1 rIL_shapeUG209_68_68_32_1 1221 26 111 24042873 1022476139 = (25033031, 1163657764) := by decide +kernel
private theorem shapeUG209_68_68_32_1_9 : pluckerChunk 209 68 68 32 277 1 34 cML_shapeUG209_68_68_32_1 rIL_shapeUG209_68_68_32_1 1221 26 85 25033031 1163657764 = (25356822, 1217644058) := by decide +kernel
private theorem shapeUG209_68_68_32_1_10 : pluckerChunk 209 68 68 32 277 1 34 cML_shapeUG209_68_68_32_1 rIL_shapeUG209_68_68_32_1 1221 26 59 25356822 1217644058 = (25375281, 1221151156) := by decide +kernel
private theorem shapeUG209_68_68_32_1_11 : pluckerChunk 209 68 68 32 277 1 34 cML_shapeUG209_68_68_32_1 rIL_shapeUG209_68_68_32_1 1221 26 33 25375281 1221151156 = (25375281, 1221151156) := by decide +kernel
private theorem shapeUG209_68_68_32_1_12 : pluckerChunk 209 68 68 32 277 1 34 cML_shapeUG209_68_68_32_1 rIL_shapeUG209_68_68_32_1 1221 26 7 25375281 1221151156 = (25375281, 1221151156) := by decide +kernel
private theorem shapeUG209_68_68_32_1_13 : pluckerChunk 209 68 68 32 277 1 34 cML_shapeUG209_68_68_32_1 rIL_shapeUG209_68_68_32_1 1221 7 0 25375281 1221151156 = (25375281, 1221151156) := by decide +kernel
theorem shapeUG209_68_68_32_1 : pluckerUGFast 209 68 68 32 277 1 = (25375281, 1221151156) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG209_68_68_32_1 root_shapeUG209_68_68_32_1 cm_shapeUG209_68_68_32_1 rl_shapeUG209_68_68_32_1
  rw [show 68 + 277 = 26 + 319 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_1_0]
  rw [show 319 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_1_1]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_1_2]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_1_3]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_1_4]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_1_5]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_1_6]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_1_7]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_1_8]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_1_9]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_1_10]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_1_11]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_1_12]
  exact shapeUG209_68_68_32_1_13

private def cML_shapeUG209_68_68_32_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 725, 756, 786, 815, 843, 870, 896, 921, 945, 968, 990, 1011, 1031, 1050, 1068, 1085, 1101, 1116, 1130, 1143, 1155, 1166, 1176, 1185, 1193, 1200, 1206, 1211, 1215, 1218, 1220]
private def rIL_shapeUG209_68_68_32_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195]
private theorem cMF_shapeUG209_68_68_32_4 : cFastB 68 68 32 277 68 68 = 1221 := by decide +kernel
private theorem root_shapeUG209_68_68_32_4 : Nat.sqrt 1221 = 34 := by decide +kernel
private theorem cm_shapeUG209_68_68_32_4 : buildCMid 68 68 32 277 (nmin (209 + 1) 68) 0 = cML_shapeUG209_68_68_32_4 := by decide +kernel
private theorem rl_shapeUG209_68_68_32_4 : buildRInf 4 1221 200 1 = rIL_shapeUG209_68_68_32_4 := by decide +kernel
private theorem shapeUG209_68_68_32_4_0 : pluckerChunk 209 68 68 32 277 4 34 cML_shapeUG209_68_68_32_4 rIL_shapeUG209_68_68_32_4 1221 26 319 0 0 = (335202, 2288838) := by decide +kernel
private theorem shapeUG209_68_68_32_4_1 : pluckerChunk 209 68 68 32 277 4 34 cML_shapeUG209_68_68_32_4 rIL_shapeUG209_68_68_32_4 1221 26 293 335202 2288838 = (2320614, 20956623) := by decide +kernel
private theorem shapeUG209_68_68_32_4_2 : pluckerChunk 209 68 68 32 277 4 34 cML_shapeUG209_68_68_32_4 rIL_shapeUG209_68_68_32_4 1221 26 267 2320614 20956623 = (6854159, 80110954) := by decide +kernel
private theorem shapeUG209_68_68_32_4_3 : pluckerChunk 209 68 68 32 277 4 34 cML_shapeUG209_68_68_32_4 rIL_shapeUG209_68_68_32_4 1221 26 241 6854159 80110954 = (11607944, 204390546) := by decide +kernel
private theorem shapeUG209_68_68_32_4_4 : pluckerChunk 209 68 68 32 277 4 34 cML_shapeUG209_68_68_32_4 rIL_shapeUG209_68_68_32_4 1221 26 215 11607944 204390546 = (15638223, 399830367) := by decide +kernel
private theorem shapeUG209_68_68_32_4_5 : pluckerChunk 209 68 68 32 277 4 34 cML_shapeUG209_68_68_32_4 rIL_shapeUG209_68_68_32_4 1221 26 189 15638223 399830367 = (18849054, 637760124) := by decide +kernel
private theorem shapeUG209_68_68_32_4_6 : pluckerChunk 209 68 68 32 277 4 34 cML_shapeUG209_68_68_32_4 rIL_shapeUG209_68_68_32_4 1221 26 163 18849054 637760124 = (21234489, 875923101) := by decide +kernel
private theorem shapeUG209_68_68_32_4_7 : pluckerChunk 209 68 68 32 277 4 34 cML_shapeUG209_68_68_32_4 rIL_shapeUG209_68_68_32_4 1221 26 137 21234489 875923101 = (22794533, 1071399406) := by decide +kernel
private theorem shapeUG209_68_68_32_4_8 : pluckerChunk 209 68 68 32 277 4 34 cML_shapeUG209_68_68_32_4 rIL_shapeUG209_68_68_32_4 1221 26 111 22794533 1071399406 = (23558426, 1186035948) := by decide +kernel
private theorem shapeUG209_68_68_32_4_9 : pluckerChunk 209 68 68 32 277 4 34 cML_shapeUG209_68_68_32_4 rIL_shapeUG209_68_68_32_4 1221 26 85 23558426 1186035948 = (23739607, 1217565062) := by decide +kernel
private theorem shapeUG209_68_68_32_4_10 : pluckerChunk 209 68 68 32 277 4 34 cML_shapeUG209_68_68_32_4 rIL_shapeUG209_68_68_32_4 1221 26 59 23739607 1217565062 = (23741354, 1217912734) := by decide +kernel
private theorem shapeUG209_68_68_32_4_11 : pluckerChunk 209 68 68 32 277 4 34 cML_shapeUG209_68_68_32_4 rIL_shapeUG209_68_68_32_4 1221 26 33 23741354 1217912734 = (23741354, 1217912734) := by decide +kernel
private theorem shapeUG209_68_68_32_4_12 : pluckerChunk 209 68 68 32 277 4 34 cML_shapeUG209_68_68_32_4 rIL_shapeUG209_68_68_32_4 1221 26 7 23741354 1217912734 = (23741354, 1217912734) := by decide +kernel
private theorem shapeUG209_68_68_32_4_13 : pluckerChunk 209 68 68 32 277 4 34 cML_shapeUG209_68_68_32_4 rIL_shapeUG209_68_68_32_4 1221 7 0 23741354 1217912734 = (23741354, 1217912734) := by decide +kernel
theorem shapeUG209_68_68_32_4 : pluckerUGFast 209 68 68 32 277 4 = (23741354, 1217912734) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG209_68_68_32_4 root_shapeUG209_68_68_32_4 cm_shapeUG209_68_68_32_4 rl_shapeUG209_68_68_32_4
  rw [show 68 + 277 = 26 + 319 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_4_0]
  rw [show 319 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_4_1]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_4_2]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_4_3]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_4_4]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_4_5]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_4_6]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_4_7]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_4_8]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_4_9]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_4_10]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_4_11]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, shapeUG209_68_68_32_4_12]
  exact shapeUG209_68_68_32_4_13

end Koala7000.MiddleBanks
