import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats230_73_73_35 : triStatsFast 230 73 73 35 = (273078, 36222966, 12905592) := by decide +kernel

private theorem shapeRank169_230_73_73_35_0 : triRankChunk 169 73 73 35 70 161 0 = 610955 := by decide +kernel
private theorem shapeRank169_230_73_73_35_1 : triRankChunk 169 73 73 35 70 91 610955 = 5147159 := by decide +kernel
private theorem shapeRank169_230_73_73_35_2 : triRankChunk 169 73 73 35 70 21 5147159 = 13130881 := by decide +kernel
private theorem shapeRank169_230_73_73_35_3 : triRankChunk 169 73 73 35 21 0 13130881 = 13403615 := by decide +kernel
theorem shapeRank169_230_73_73_35 : triRankFastB 169 230 73 73 35 = 13403615 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 70 + 161 by decide, triRankChunk_add, Nat.zero_add, shapeRank169_230_73_73_35_0]
  rw [show 161 = 70 + 91 by decide, triRankChunk_add, Nat.zero_add, shapeRank169_230_73_73_35_1]
  rw [show 91 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, shapeRank169_230_73_73_35_2]
  exact shapeRank169_230_73_73_35_3

private def cML_shapeUG230_73_73_35_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 809, 843, 876, 908, 939, 969, 998, 1026, 1053, 1079, 1104, 1128, 1151, 1173, 1194, 1214, 1233, 1251, 1268, 1284, 1299, 1313, 1326, 1338, 1349, 1359, 1368, 1376, 1383, 1389, 1394, 1398, 1401, 1403]
private def rIL_shapeUG230_73_73_35_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388]
private theorem cMF_shapeUG230_73_73_35_3 : cFastB 73 73 35 303 73 73 = 1404 := by decide +kernel
private theorem root_shapeUG230_73_73_35_3 : Nat.sqrt 1404 = 37 := by decide +kernel
private theorem cm_shapeUG230_73_73_35_3 : buildCMid 73 73 35 303 (nmin (230 + 1) 73) 0 = cML_shapeUG230_73_73_35_3 := by decide +kernel
private theorem rl_shapeUG230_73_73_35_3 : buildRInf 3 1404 200 1 = rIL_shapeUG230_73_73_35_3 := by decide +kernel
private theorem shapeUG230_73_73_35_3_0 : pluckerChunk 230 73 73 35 303 3 37 cML_shapeUG230_73_73_35_3 rIL_shapeUG230_73_73_35_3 1404 26 350 0 0 = (373240, 2174780) := by decide +kernel
private theorem shapeUG230_73_73_35_3_1 : pluckerChunk 230 73 73 35 303 3 37 cML_shapeUG230_73_73_35_3 rIL_shapeUG230_73_73_35_3 1404 26 324 373240 2174780 = (2601180, 20872023) := by decide +kernel
private theorem shapeUG230_73_73_35_3_2 : pluckerChunk 230 73 73 35 303 3 37 cML_shapeUG230_73_73_35_3 rIL_shapeUG230_73_73_35_3 1404 26 298 2601180 20872023 = (7970341, 82462173) := by decide +kernel
private theorem shapeUG230_73_73_35_3_3 : pluckerChunk 230 73 73 35 303 3 37 cML_shapeUG230_73_73_35_3 rIL_shapeUG230_73_73_35_3 1404 26 272 7970341 82462173 = (14291389, 217694663) := by decide +kernel
private theorem shapeUG230_73_73_35_3_4 : pluckerChunk 230 73 73 35 303 3 37 cML_shapeUG230_73_73_35_3 rIL_shapeUG230_73_73_35_3 1404 26 246 14291389 217694663 = (19876110, 447213782) := by decide +kernel
private theorem shapeUG230_73_73_35_3_5 : pluckerChunk 230 73 73 35 303 3 37 cML_shapeUG230_73_73_35_3 rIL_shapeUG230_73_73_35_3 1404 26 220 19876110 447213782 = (24543213, 755130290) := by decide +kernel
private theorem shapeUG230_73_73_35_3_6 : pluckerChunk 230 73 73 35 303 3 37 cML_shapeUG230_73_73_35_3 rIL_shapeUG230_73_73_35_3 1404 26 194 24543213 755130290 = (28261395, 1096448826) := by decide +kernel
private theorem shapeUG230_73_73_35_3_7 : pluckerChunk 230 73 73 35 303 3 37 cML_shapeUG230_73_73_35_3 rIL_shapeUG230_73_73_35_3 1404 26 168 28261395 1096448826 = (31030473, 1421835394) := by decide +kernel
private theorem shapeUG230_73_73_35_3_8 : pluckerChunk 230 73 73 35 303 3 37 cML_shapeUG230_73_73_35_3 rIL_shapeUG230_73_73_35_3 1404 26 142 31030473 1421835394 = (32850592, 1681959496) := by decide +kernel
private theorem shapeUG230_73_73_35_3_9 : pluckerChunk 230 73 73 35 303 3 37 cML_shapeUG230_73_73_35_3 rIL_shapeUG230_73_73_35_3 1404 26 116 32850592 1681959496 = (33763972, 1835110823) := by decide +kernel
private theorem shapeUG230_73_73_35_3_10 : pluckerChunk 230 73 73 35 303 3 37 cML_shapeUG230_73_73_35_3 rIL_shapeUG230_73_73_35_3 1404 26 90 33763972 1835110823 = (34005408, 1881445061) := by decide +kernel
private theorem shapeUG230_73_73_35_3_11 : pluckerChunk 230 73 73 35 303 3 37 cML_shapeUG230_73_73_35_3 rIL_shapeUG230_73_73_35_3 1404 26 64 34005408 1881445061 = (34010488, 1882545030) := by decide +kernel
private theorem shapeUG230_73_73_35_3_12 : pluckerChunk 230 73 73 35 303 3 37 cML_shapeUG230_73_73_35_3 rIL_shapeUG230_73_73_35_3 1404 26 38 34010488 1882545030 = (34010488, 1882545030) := by decide +kernel
private theorem shapeUG230_73_73_35_3_13 : pluckerChunk 230 73 73 35 303 3 37 cML_shapeUG230_73_73_35_3 rIL_shapeUG230_73_73_35_3 1404 26 12 34010488 1882545030 = (34010488, 1882545030) := by decide +kernel
private theorem shapeUG230_73_73_35_3_14 : pluckerChunk 230 73 73 35 303 3 37 cML_shapeUG230_73_73_35_3 rIL_shapeUG230_73_73_35_3 1404 12 0 34010488 1882545030 = (34010488, 1882545030) := by decide +kernel
theorem shapeUG230_73_73_35_3 : pluckerUGFast 230 73 73 35 303 3 = (34010488, 1882545030) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG230_73_73_35_3 root_shapeUG230_73_73_35_3 cm_shapeUG230_73_73_35_3 rl_shapeUG230_73_73_35_3
  rw [show 73 + 303 = 26 + 350 by decide, pluckerChunk_add, Nat.zero_add, shapeUG230_73_73_35_3_0]
  rw [show 350 = 26 + 324 by decide, pluckerChunk_add, Nat.zero_add, shapeUG230_73_73_35_3_1]
  rw [show 324 = 26 + 298 by decide, pluckerChunk_add, Nat.zero_add, shapeUG230_73_73_35_3_2]
  rw [show 298 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, shapeUG230_73_73_35_3_3]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, shapeUG230_73_73_35_3_4]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, shapeUG230_73_73_35_3_5]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, shapeUG230_73_73_35_3_6]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, shapeUG230_73_73_35_3_7]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, shapeUG230_73_73_35_3_8]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, shapeUG230_73_73_35_3_9]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, shapeUG230_73_73_35_3_10]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, shapeUG230_73_73_35_3_11]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, shapeUG230_73_73_35_3_12]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, shapeUG230_73_73_35_3_13]
  exact shapeUG230_73_73_35_3_14

end Koala7000.MiddleBanks
