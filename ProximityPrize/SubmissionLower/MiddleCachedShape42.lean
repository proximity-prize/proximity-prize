import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats231_74_74_34 : triStatsFast 231 74 74 34 = (279825, 37322915, 13370980) := by decide +kernel

private theorem shapeRank170_231_74_74_34_0 : triRankChunk 170 74 74 34 70 162 0 = 637641 := by decide +kernel
private theorem shapeRank170_231_74_74_34_1 : triRankChunk 170 74 74 34 70 92 637641 = 5282970 := by decide +kernel
private theorem shapeRank170_231_74_74_34_2 : triRankChunk 170 74 74 34 70 22 5282970 = 13510453 := by decide +kernel
private theorem shapeRank170_231_74_74_34_3 : triRankChunk 170 74 74 34 22 0 13510453 = 13822655 := by decide +kernel
theorem shapeRank170_231_74_74_34 : triRankFastB 170 231 74 74 34 = 13822655 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 70 + 162 by decide, triRankChunk_add, Nat.zero_add, shapeRank170_231_74_74_34_0]
  rw [show 162 = 70 + 92 by decide, triRankChunk_add, Nat.zero_add, shapeRank170_231_74_74_34_1]
  rw [show 92 = 70 + 22 by decide, triRankChunk_add, Nat.zero_add, shapeRank170_231_74_74_34_2]
  exact shapeRank170_231_74_74_34_3

private def cML_shapeUG231_74_74_34_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 874, 907, 939, 970, 1000, 1029, 1057, 1084, 1110, 1135, 1159, 1182, 1204, 1225, 1245, 1264, 1282, 1299, 1315, 1330, 1344, 1357, 1369, 1380, 1390, 1399, 1407, 1414, 1420, 1425, 1429, 1432, 1434]
private def rIL_shapeUG231_74_74_34_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397]
private theorem cMF_shapeUG231_74_74_34_2 : cFastB 74 74 34 305 74 74 = 1435 := by decide +kernel
private theorem root_shapeUG231_74_74_34_2 : Nat.sqrt 1435 = 37 := by decide +kernel
private theorem cm_shapeUG231_74_74_34_2 : buildCMid 74 74 34 305 (nmin (231 + 1) 74) 0 = cML_shapeUG231_74_74_34_2 := by decide +kernel
private theorem rl_shapeUG231_74_74_34_2 : buildRInf 2 1435 200 1 = rIL_shapeUG231_74_74_34_2 := by decide +kernel
private theorem shapeUG231_74_74_34_2_0 : pluckerChunk 231 74 74 34 305 2 37 cML_shapeUG231_74_74_34_2 rIL_shapeUG231_74_74_34_2 1435 26 353 0 0 = (376698, 1818186) := by decide +kernel
private theorem shapeUG231_74_74_34_2_1 : pluckerChunk 231 74 74 34 305 2 37 cML_shapeUG231_74_74_34_2 rIL_shapeUG231_74_74_34_2 1435 26 327 376698 1818186 = (2626686, 18448611) := by decide +kernel
private theorem shapeUG231_74_74_34_2_2 : pluckerChunk 231 74 74 34 305 2 37 cML_shapeUG231_74_74_34_2 rIL_shapeUG231_74_74_34_2 1435 26 301 2626686 18448611 = (8073079, 75200533) := by decide +kernel
private theorem shapeUG231_74_74_34_2_3 : pluckerChunk 231 74 74 34 305 2 37 cML_shapeUG231_74_74_34_2 rIL_shapeUG231_74_74_34_2 1435 26 275 8073079 75200533 = (14625526, 202898315) := by decide +kernel
private theorem shapeUG231_74_74_34_2_4 : pluckerChunk 231 74 74 34 305 2 37 cML_shapeUG231_74_74_34_2 rIL_shapeUG231_74_74_34_2 1435 26 249 14625526 202898315 = (20469136, 425026127) := by decide +kernel
private theorem shapeUG231_74_74_34_2_5 : pluckerChunk 231 74 74 34 305 2 37 cML_shapeUG231_74_74_34_2 rIL_shapeUG231_74_74_34_2 1435 26 223 20469136 425026127 = (25391911, 732121800) := by decide +kernel
private theorem shapeUG231_74_74_34_2_6 : pluckerChunk 231 74 74 34 305 2 37 cML_shapeUG231_74_74_34_2 rIL_shapeUG231_74_74_34_2 1435 26 197 25391911 732121800 = (29345380, 1080773922) := by decide +kernel
private theorem shapeUG231_74_74_34_2_7 : pluckerChunk 231 74 74 34 305 2 37 cML_shapeUG231_74_74_34_2 rIL_shapeUG231_74_74_34_2 1435 26 171 29345380 1080773922 = (32328789, 1420623172) := by decide +kernel
private theorem shapeUG231_74_74_34_2_8 : pluckerChunk 231 74 74 34 305 2 37 cML_shapeUG231_74_74_34_2 rIL_shapeUG231_74_74_34_2 1435 26 145 32328789 1420623172 = (34342176, 1701232282) := by decide +kernel
private theorem shapeUG231_74_74_34_2_9 : pluckerChunk 231 74 74 34 305 2 37 cML_shapeUG231_74_74_34_2 rIL_shapeUG231_74_74_34_2 1435 26 119 34342176 1701232282 = (35415742, 1877538299) := by decide +kernel
private theorem shapeUG231_74_74_34_2_10 : pluckerChunk 231 74 74 34 305 2 37 cML_shapeUG231_74_74_34_2 rIL_shapeUG231_74_74_34_2 1435 26 93 35415742 1877538299 = (35751116, 1940790955) := by decide +kernel
private theorem shapeUG231_74_74_34_2_11 : pluckerChunk 231 74 74 34 305 2 37 cML_shapeUG231_74_74_34_2 rIL_shapeUG231_74_74_34_2 1435 26 67 35751116 1940790955 = (35767622, 1944298316) := by decide +kernel
private theorem shapeUG231_74_74_34_2_12 : pluckerChunk 231 74 74 34 305 2 37 cML_shapeUG231_74_74_34_2 rIL_shapeUG231_74_74_34_2 1435 26 41 35767622 1944298316 = (35767622, 1944298316) := by decide +kernel
private theorem shapeUG231_74_74_34_2_13 : pluckerChunk 231 74 74 34 305 2 37 cML_shapeUG231_74_74_34_2 rIL_shapeUG231_74_74_34_2 1435 26 15 35767622 1944298316 = (35767622, 1944298316) := by decide +kernel
private theorem shapeUG231_74_74_34_2_14 : pluckerChunk 231 74 74 34 305 2 37 cML_shapeUG231_74_74_34_2 rIL_shapeUG231_74_74_34_2 1435 15 0 35767622 1944298316 = (35767622, 1944298316) := by decide +kernel
theorem shapeUG231_74_74_34_2 : pluckerUGFast 231 74 74 34 305 2 = (35767622, 1944298316) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG231_74_74_34_2 root_shapeUG231_74_74_34_2 cm_shapeUG231_74_74_34_2 rl_shapeUG231_74_74_34_2
  rw [show 74 + 305 = 26 + 353 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_34_2_0]
  rw [show 353 = 26 + 327 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_34_2_1]
  rw [show 327 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_34_2_2]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_34_2_3]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_34_2_4]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_34_2_5]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_34_2_6]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_34_2_7]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_34_2_8]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_34_2_9]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_34_2_10]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_34_2_11]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_34_2_12]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, shapeUG231_74_74_34_2_13]
  exact shapeUG231_74_74_34_2_14

end Koala7000.MiddleBanks
