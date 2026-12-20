import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats228_74_74_34 : triStatsFast 228 74 74 34 = (275520, 36332765, 13159930) := by decide +kernel

private theorem shapeRank168_228_74_74_34_0 : triRankChunk 168 74 74 34 70 159 0 = 665598 := by decide +kernel
private theorem shapeRank168_228_74_74_34_1 : triRankChunk 168 74 74 34 70 89 665598 = 5396150 := by decide +kernel
private theorem shapeRank168_228_74_74_34_2 : triRankChunk 168 74 74 34 70 19 5396150 = 13236710 := by decide +kernel
private theorem shapeRank168_228_74_74_34_3 : triRankChunk 168 74 74 34 19 0 13236710 = 13442195 := by decide +kernel
theorem shapeRank168_228_74_74_34 : triRankFastB 168 228 74 74 34 = 13442195 := by
  apply triRankFastB_of_chunk
  rw [show 228 + 1 = 70 + 159 by decide, triRankChunk_add, Nat.zero_add, shapeRank168_228_74_74_34_0]
  rw [show 159 = 70 + 89 by decide, triRankChunk_add, Nat.zero_add, shapeRank168_228_74_74_34_1]
  rw [show 89 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, shapeRank168_228_74_74_34_2]
  exact shapeRank168_228_74_74_34_3

private def cML_shapeUG228_74_74_34_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 874, 907, 939, 970, 1000, 1029, 1057, 1084, 1110, 1135, 1159, 1182, 1204, 1225, 1245, 1264, 1282, 1299, 1315, 1330, 1344, 1357, 1369, 1380, 1390, 1399, 1407, 1414, 1420, 1425, 1429, 1432, 1434]
private def rIL_shapeUG228_74_74_34_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419]
private theorem cMF_shapeUG228_74_74_34_6 : cFastB 74 74 34 302 74 74 = 1435 := by decide +kernel
private theorem root_shapeUG228_74_74_34_6 : Nat.sqrt 1435 = 37 := by decide +kernel
private theorem cm_shapeUG228_74_74_34_6 : buildCMid 74 74 34 302 (nmin (228 + 1) 74) 0 = cML_shapeUG228_74_74_34_6 := by decide +kernel
private theorem rl_shapeUG228_74_74_34_6 : buildRInf 6 1435 200 1 = rIL_shapeUG228_74_74_34_6 := by decide +kernel
private theorem shapeUG228_74_74_34_6_0 : pluckerChunk 228 74 74 34 302 6 37 cML_shapeUG228_74_74_34_6 rIL_shapeUG228_74_74_34_6 1435 26 350 0 0 = (364595, 3218305) := by decide +kernel
private theorem shapeUG228_74_74_34_6_1 : pluckerChunk 228 74 74 34 302 6 37 cML_shapeUG228_74_74_34_6 rIL_shapeUG228_74_74_34_6 1435 26 324 364595 3218305 = (2537415, 27976083) := by decide +kernel
private theorem shapeUG228_74_74_34_6_2 : pluckerChunk 228 74 74 34 302 6 37 cML_shapeUG228_74_74_34_6 rIL_shapeUG228_74_74_34_6 1435 26 298 2537415 27976083 = (7780899, 103829089) := by decide +kernel
private theorem shapeUG228_74_74_34_6_3 : pluckerChunk 228 74 74 34 302 6 37 cML_shapeUG228_74_74_34_6 rIL_shapeUG228_74_74_34_6 1435 26 272 7780899 103829089 = (13998533, 261680945) := by decide +kernel
private theorem shapeUG228_74_74_34_6_4 : pluckerChunk 228 74 74 34 302 6 37 cML_shapeUG228_74_74_34_6 rIL_shapeUG228_74_74_34_6 1435 26 246 13998533 261680945 = (19406096, 514075748) := by decide +kernel
private theorem shapeUG228_74_74_34_6_5 : pluckerChunk 228 74 74 34 302 6 37 cML_shapeUG228_74_74_34_6 rIL_shapeUG228_74_74_34_6 1435 26 220 19406096 514075748 = (23861026, 834857018) := by decide +kernel
private theorem shapeUG228_74_74_34_6_6 : pluckerChunk 228 74 74 34 302 6 37 cML_shapeUG228_74_74_34_6 rIL_shapeUG228_74_74_34_6 1435 26 194 23861026 834857018 = (27345897, 1175821525) := by decide +kernel
private theorem shapeUG228_74_74_34_6_7 : pluckerChunk 228 74 74 34 302 6 37 cML_shapeUG228_74_74_34_6 rIL_shapeUG228_74_74_34_6 1435 26 168 27345897 1175821525 = (29860708, 1486526244) := by decide +kernel
private theorem shapeUG228_74_74_34_6_8 : pluckerChunk 228 74 74 34 302 6 37 cML_shapeUG228_74_74_34_6 rIL_shapeUG228_74_74_34_6 1435 26 142 29860708 1486526244 = (31406720, 1716733892) := by decide +kernel
private theorem shapeUG228_74_74_34_6_9 : pluckerChunk 228 74 74 34 302 6 37 cML_shapeUG228_74_74_34_6 rIL_shapeUG228_74_74_34_6 1435 26 116 31406720 1716733892 = (32069551, 1831848629) := by decide +kernel
private theorem shapeUG228_74_74_34_6_10 : pluckerChunk 228 74 74 34 302 6 37 cML_shapeUG228_74_74_34_6 rIL_shapeUG228_74_74_34_6 1435 26 90 32069551 1831848629 = (32178231, 1853327553) := by decide +kernel
private theorem shapeUG228_74_74_34_6_11 : pluckerChunk 228 74 74 34 302 6 37 cML_shapeUG228_74_74_34_6 rIL_shapeUG228_74_74_34_6 1435 26 64 32178231 1853327553 = (32178231, 1853327553) := by decide +kernel
private theorem shapeUG228_74_74_34_6_12 : pluckerChunk 228 74 74 34 302 6 37 cML_shapeUG228_74_74_34_6 rIL_shapeUG228_74_74_34_6 1435 26 38 32178231 1853327553 = (32178231, 1853327553) := by decide +kernel
private theorem shapeUG228_74_74_34_6_13 : pluckerChunk 228 74 74 34 302 6 37 cML_shapeUG228_74_74_34_6 rIL_shapeUG228_74_74_34_6 1435 26 12 32178231 1853327553 = (32178231, 1853327553) := by decide +kernel
private theorem shapeUG228_74_74_34_6_14 : pluckerChunk 228 74 74 34 302 6 37 cML_shapeUG228_74_74_34_6 rIL_shapeUG228_74_74_34_6 1435 12 0 32178231 1853327553 = (32178231, 1853327553) := by decide +kernel
theorem shapeUG228_74_74_34_6 : pluckerUGFast 228 74 74 34 302 6 = (32178231, 1853327553) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG228_74_74_34_6 root_shapeUG228_74_74_34_6 cm_shapeUG228_74_74_34_6 rl_shapeUG228_74_74_34_6
  rw [show 74 + 302 = 26 + 350 by decide, pluckerChunk_add, Nat.zero_add, shapeUG228_74_74_34_6_0]
  rw [show 350 = 26 + 324 by decide, pluckerChunk_add, Nat.zero_add, shapeUG228_74_74_34_6_1]
  rw [show 324 = 26 + 298 by decide, pluckerChunk_add, Nat.zero_add, shapeUG228_74_74_34_6_2]
  rw [show 298 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, shapeUG228_74_74_34_6_3]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, shapeUG228_74_74_34_6_4]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, shapeUG228_74_74_34_6_5]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, shapeUG228_74_74_34_6_6]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, shapeUG228_74_74_34_6_7]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, shapeUG228_74_74_34_6_8]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, shapeUG228_74_74_34_6_9]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, shapeUG228_74_74_34_6_10]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, shapeUG228_74_74_34_6_11]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, shapeUG228_74_74_34_6_12]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, shapeUG228_74_74_34_6_13]
  exact shapeUG228_74_74_34_6_14

end Koala7000.MiddleBanks
