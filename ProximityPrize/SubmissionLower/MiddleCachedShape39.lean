import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats227_73_73_34 : triStatsFast 227 73 73 34 = (268100, 35157500, 12646690) := by decide +kernel

private theorem shapeRank167_227_73_73_34_0 : triRankChunk 167 73 73 34 70 158 0 = 636060 := by decide +kernel
private theorem shapeRank167_227_73_73_34_1 : triRankChunk 167 73 73 34 70 88 636060 = 5242755 := by decide +kernel
private theorem shapeRank167_227_73_73_34_2 : triRankChunk 167 73 73 34 70 18 5242755 = 12820110 := by decide +kernel
private theorem shapeRank167_227_73_73_34_3 : triRankChunk 167 73 73 34 18 0 12820110 = 12995955 := by decide +kernel
theorem shapeRank167_227_73_73_34 : triRankFastB 167 227 73 73 34 = 12995955 := by
  apply triRankFastB_of_chunk
  rw [show 227 + 1 = 70 + 158 by decide, triRankChunk_add, Nat.zero_add, shapeRank167_227_73_73_34_0]
  rw [show 158 = 70 + 88 by decide, triRankChunk_add, Nat.zero_add, shapeRank167_227_73_73_34_1]
  rw [show 88 = 70 + 18 by decide, triRankChunk_add, Nat.zero_add, shapeRank167_227_73_73_34_2]
  exact shapeRank167_227_73_73_34_3

private def cML_shapeUG227_73_73_34_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 839, 872, 904, 935, 965, 994, 1022, 1049, 1075, 1100, 1124, 1147, 1169, 1190, 1210, 1229, 1247, 1264, 1280, 1295, 1309, 1322, 1334, 1345, 1355, 1364, 1372, 1379, 1385, 1390, 1394, 1397, 1399]
private def rIL_shapeUG227_73_73_34_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381]
private theorem cMF_shapeUG227_73_73_34_6 : cFastB 73 73 34 300 73 73 = 1400 := by decide +kernel
private theorem root_shapeUG227_73_73_34_6 : Nat.sqrt 1400 = 37 := by decide +kernel
private theorem cm_shapeUG227_73_73_34_6 : buildCMid 73 73 34 300 (nmin (227 + 1) 73) 0 = cML_shapeUG227_73_73_34_6 := by decide +kernel
private theorem rl_shapeUG227_73_73_34_6 : buildRInf 6 1400 200 1 = rIL_shapeUG227_73_73_34_6 := by decide +kernel
private theorem shapeUG227_73_73_34_6_0 : pluckerChunk 227 73 73 34 300 6 37 cML_shapeUG227_73_73_34_6 rIL_shapeUG227_73_73_34_6 1400 26 347 0 0 = (362866, 3203066) := by decide +kernel
private theorem shapeUG227_73_73_34_6_1 : pluckerChunk 227 73 73 34 300 6 37 cML_shapeUG227_73_73_34_6 rIL_shapeUG227_73_73_34_6 1400 26 321 362866 3203066 = (2524662, 27836187) := by decide +kernel
private theorem shapeUG227_73_73_34_6_2 : pluckerChunk 227 73 73 34 300 6 37 cML_shapeUG227_73_73_34_6 rIL_shapeUG227_73_73_34_6 1400 26 295 2524662 27836187 = (7715379, 103261396) := by decide +kernel
private theorem shapeUG227_73_73_34_6_3 : pluckerChunk 227 73 73 34 300 6 37 cML_shapeUG227_73_73_34_6 rIL_shapeUG227_73_73_34_6 1400 26 269 7715379 103261396 = (13740254, 259830446) := by decide +kernel
private theorem shapeUG227_73_73_34_6_4 : pluckerChunk 227 73 73 34 300 6 37 cML_shapeUG227_73_73_34_6 rIL_shapeUG227_73_73_34_6 1400 26 243 13740254 259830446 = (18961666, 508606605) := by decide +kernel
private theorem shapeUG227_73_73_34_6_5 : pluckerChunk 227 73 73 34 300 6 37 cML_shapeUG227_73_73_34_6 rIL_shapeUG227_73_73_34_6 1400 26 217 18961666 508606605 = (23250106, 822046485) := by decide +kernel
private theorem shapeUG227_73_73_34_6_6 : pluckerChunk 227 73 73 34 300 6 37 cML_shapeUG227_73_73_34_6 rIL_shapeUG227_73_73_34_6 1400 26 191 23250106 822046485 = (26592146, 1152643245) := by decide +kernel
private theorem shapeUG227_73_73_34_6_7 : pluckerChunk 227 73 73 34 300 6 37 cML_shapeUG227_73_73_34_6 rIL_shapeUG227_73_73_34_6 1400 26 165 26592146 1152643245 = (28987786, 1451184085) := by decide +kernel
private theorem shapeUG227_73_73_34_6_8 : pluckerChunk 227 73 73 34 300 6 37 cML_shapeUG227_73_73_34_6 rIL_shapeUG227_73_73_34_6 1400 26 139 28987786 1451184085 = (30438741, 1668737864) := by decide +kernel
private theorem shapeUG227_73_73_34_6_9 : pluckerChunk 227 73 73 34 300 6 37 cML_shapeUG227_73_73_34_6 rIL_shapeUG227_73_73_34_6 1400 26 113 30438741 1668737864 = (31038080, 1773413409) := by decide +kernel
private theorem shapeUG227_73_73_34_6_10 : pluckerChunk 227 73 73 34 300 6 37 cML_shapeUG227_73_73_34_6 rIL_shapeUG227_73_73_34_6 1400 26 87 31038080 1773413409 = (31124316, 1790524241) := by decide +kernel
private theorem shapeUG227_73_73_34_6_11 : pluckerChunk 227 73 73 34 300 6 37 cML_shapeUG227_73_73_34_6 rIL_shapeUG227_73_73_34_6 1400 26 61 31124316 1790524241 = (31124316, 1790524241) := by decide +kernel
private theorem shapeUG227_73_73_34_6_12 : pluckerChunk 227 73 73 34 300 6 37 cML_shapeUG227_73_73_34_6 rIL_shapeUG227_73_73_34_6 1400 26 35 31124316 1790524241 = (31124316, 1790524241) := by decide +kernel
private theorem shapeUG227_73_73_34_6_13 : pluckerChunk 227 73 73 34 300 6 37 cML_shapeUG227_73_73_34_6 rIL_shapeUG227_73_73_34_6 1400 26 9 31124316 1790524241 = (31124316, 1790524241) := by decide +kernel
private theorem shapeUG227_73_73_34_6_14 : pluckerChunk 227 73 73 34 300 6 37 cML_shapeUG227_73_73_34_6 rIL_shapeUG227_73_73_34_6 1400 9 0 31124316 1790524241 = (31124316, 1790524241) := by decide +kernel
theorem shapeUG227_73_73_34_6 : pluckerUGFast 227 73 73 34 300 6 = (31124316, 1790524241) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG227_73_73_34_6 root_shapeUG227_73_73_34_6 cm_shapeUG227_73_73_34_6 rl_shapeUG227_73_73_34_6
  rw [show 73 + 300 = 26 + 347 by decide, pluckerChunk_add, Nat.zero_add, shapeUG227_73_73_34_6_0]
  rw [show 347 = 26 + 321 by decide, pluckerChunk_add, Nat.zero_add, shapeUG227_73_73_34_6_1]
  rw [show 321 = 26 + 295 by decide, pluckerChunk_add, Nat.zero_add, shapeUG227_73_73_34_6_2]
  rw [show 295 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, shapeUG227_73_73_34_6_3]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, shapeUG227_73_73_34_6_4]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, shapeUG227_73_73_34_6_5]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, shapeUG227_73_73_34_6_6]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, shapeUG227_73_73_34_6_7]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, shapeUG227_73_73_34_6_8]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, shapeUG227_73_73_34_6_9]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, shapeUG227_73_73_34_6_10]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, shapeUG227_73_73_34_6_11]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, shapeUG227_73_73_34_6_12]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, shapeUG227_73_73_34_6_13]
  exact shapeUG227_73_73_34_6_14

end Koala7000.MiddleBanks
