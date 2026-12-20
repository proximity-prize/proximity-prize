import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats203_63_63_25 : triStatsFast 203 63 63 25 = (174915, 20416045, 7006220) := by decide +kernel

private theorem shapeRank149_203_63_63_25_0 : triRankChunk 149 63 63 25 70 134 0 = 488508 := by decide +kernel
private theorem shapeRank149_203_63_63_25_1 : triRankChunk 149 63 63 25 70 64 488508 = 4153016 := by decide +kernel
private theorem shapeRank149_203_63_63_25_2 : triRankChunk 149 63 63 25 64 0 4153016 = 7598926 := by decide +kernel
theorem shapeRank149_203_63_63_25 : triRankFastB 149 203 63 63 25 = 7598926 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 70 + 134 by decide, triRankChunk_add, Nat.zero_add, shapeRank149_203_63_63_25_0]
  rw [show 134 = 70 + 64 by decide, triRankChunk_add, Nat.zero_add, shapeRank149_203_63_63_25_1]
  exact shapeRank149_203_63_63_25_2

private def cML_shapeUG203_63_63_25_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 611, 637, 663, 689, 714, 738, 761, 783, 804, 824, 843, 861, 878, 894, 909, 923, 936, 948, 959, 969, 978, 986, 993, 999, 1004, 1008, 1011, 1013]
private def rIL_shapeUG203_63_63_25_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956, 991]
private theorem cMF_shapeUG203_63_63_25_12 : cFastB 63 63 25 266 63 63 = 1014 := by decide +kernel
private theorem root_shapeUG203_63_63_25_12 : Nat.sqrt 1014 = 31 := by decide +kernel
private theorem cm_shapeUG203_63_63_25_12 : buildCMid 63 63 25 266 (nmin (203 + 1) 63) 0 = cML_shapeUG203_63_63_25_12 := by decide +kernel
private theorem rl_shapeUG203_63_63_25_12 : buildRInf 12 1014 200 1 = rIL_shapeUG203_63_63_25_12 := by decide +kernel
private theorem shapeUG203_63_63_25_12_0 : pluckerChunk 203 63 63 25 266 12 31 cML_shapeUG203_63_63_25_12 rIL_shapeUG203_63_63_25_12 1014 26 303 0 0 = (310996, 4611872) := by decide +kernel
private theorem shapeUG203_63_63_25_12_1 : pluckerChunk 203 63 63 25 266 12 31 cML_shapeUG203_63_63_25_12 rIL_shapeUG203_63_63_25_12 1014 26 277 310996 4611872 = (2142072, 36491739) := by decide +kernel
private theorem shapeUG203_63_63_25_12_2 : pluckerChunk 203 63 63 25 266 12 31 cML_shapeUG203_63_63_25_12 rIL_shapeUG203_63_63_25_12 1014 26 251 2142072 36491739 = (5845443, 123430237) := by decide +kernel
private theorem shapeUG203_63_63_25_12_3 : pluckerChunk 203 63 63 25 266 12 31 cML_shapeUG203_63_63_25_12 rIL_shapeUG203_63_63_25_12 1014 26 225 5845443 123430237 = (9220801, 272851758) := by decide +kernel
private theorem shapeUG203_63_63_25_12_4 : pluckerChunk 203 63 63 25 266 12 31 cML_shapeUG203_63_63_25_12 rIL_shapeUG203_63_63_25_12 1014 26 199 9220801 272851758 = (11914531, 461486581) := by decide +kernel
private theorem shapeUG203_63_63_25_12_5 : pluckerChunk 203 63 63 25 266 12 31 cML_shapeUG203_63_63_25_12 rIL_shapeUG203_63_63_25_12 1014 26 173 11914531 461486581 = (13922797, 654130760) := by decide +kernel
private theorem shapeUG203_63_63_25_12_6 : pluckerChunk 203 63 63 25 266 12 31 cML_shapeUG203_63_63_25_12 rIL_shapeUG203_63_63_25_12 1014 26 147 13922797 654130760 = (15245599, 815140167) := by decide +kernel
private theorem shapeUG203_63_63_25_12_7 : pluckerChunk 203 63 63 25 266 12 31 cML_shapeUG203_63_63_25_12 rIL_shapeUG203_63_63_25_12 1014 26 121 15245599 815140167 = (15888142, 909673715) := by decide +kernel
private theorem shapeUG203_63_63_25_12_8 : pluckerChunk 203 63 63 25 266 12 31 cML_shapeUG203_63_63_25_12 rIL_shapeUG203_63_63_25_12 1014 26 95 15888142 909673715 = (16012526, 931004266) := by decide +kernel
private theorem shapeUG203_63_63_25_12_9 : pluckerChunk 203 63 63 25 266 12 31 cML_shapeUG203_63_63_25_12 rIL_shapeUG203_63_63_25_12 1014 26 69 16012526 931004266 = (16012630, 931024938) := by decide +kernel
private theorem shapeUG203_63_63_25_12_10 : pluckerChunk 203 63 63 25 266 12 31 cML_shapeUG203_63_63_25_12 rIL_shapeUG203_63_63_25_12 1014 26 43 16012630 931024938 = (16012630, 931024938) := by decide +kernel
private theorem shapeUG203_63_63_25_12_11 : pluckerChunk 203 63 63 25 266 12 31 cML_shapeUG203_63_63_25_12 rIL_shapeUG203_63_63_25_12 1014 26 17 16012630 931024938 = (16012630, 931024938) := by decide +kernel
private theorem shapeUG203_63_63_25_12_12 : pluckerChunk 203 63 63 25 266 12 31 cML_shapeUG203_63_63_25_12 rIL_shapeUG203_63_63_25_12 1014 17 0 16012630 931024938 = (16012630, 931024938) := by decide +kernel
theorem shapeUG203_63_63_25_12 : pluckerUGFast 203 63 63 25 266 12 = (16012630, 931024938) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG203_63_63_25_12 root_shapeUG203_63_63_25_12 cm_shapeUG203_63_63_25_12 rl_shapeUG203_63_63_25_12
  rw [show 63 + 266 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_63_63_25_12_0]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_63_63_25_12_1]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_63_63_25_12_2]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_63_63_25_12_3]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_63_63_25_12_4]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_63_63_25_12_5]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_63_63_25_12_6]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_63_63_25_12_7]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_63_63_25_12_8]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_63_63_25_12_9]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_63_63_25_12_10]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_63_63_25_12_11]
  exact shapeUG203_63_63_25_12_12

private def cML_shapeUG203_63_63_25_48 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 611, 637, 663, 689, 714, 738, 761, 783, 804, 824, 843, 861, 878, 894, 909, 923, 936, 948, 959, 969, 978, 986, 993, 999, 1004, 1008, 1011, 1013]
private def rIL_shapeUG203_63_63_25_48 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem cMF_shapeUG203_63_63_25_48 : cFastB 63 63 25 266 63 63 = 1014 := by decide +kernel
private theorem root_shapeUG203_63_63_25_48 : Nat.sqrt 1014 = 31 := by decide +kernel
private theorem cm_shapeUG203_63_63_25_48 : buildCMid 63 63 25 266 (nmin (203 + 1) 63) 0 = cML_shapeUG203_63_63_25_48 := by decide +kernel
private theorem rl_shapeUG203_63_63_25_48 : buildRInf 48 1014 200 1 = rIL_shapeUG203_63_63_25_48 := by decide +kernel
private theorem shapeUG203_63_63_25_48_0 : pluckerChunk 203 63 63 25 266 48 31 cML_shapeUG203_63_63_25_48 rIL_shapeUG203_63_63_25_48 1014 26 303 0 0 = (248752, 12644876) := by decide +kernel
private theorem shapeUG203_63_63_25_48_1 : pluckerChunk 203 63 63 25 266 48 31 cML_shapeUG203_63_63_25_48 rIL_shapeUG203_63_63_25_48 1014 26 277 248752 12644876 = (1682964, 89287539) := by decide +kernel
private theorem shapeUG203_63_63_25_48_2 : pluckerChunk 203 63 63 25 266 48 31 cML_shapeUG203_63_63_25_48 rIL_shapeUG203_63_63_25_48 1014 26 251 1682964 89287539 = (4473841, 258127521) := by decide +kernel
private theorem shapeUG203_63_63_25_48_3 : pluckerChunk 203 63 63 25 266 48 31 cML_shapeUG203_63_63_25_48 rIL_shapeUG203_63_63_25_48 1014 26 225 4473841 258127521 = (6807289, 454049338) := by decide +kernel
private theorem shapeUG203_63_63_25_48_4 : pluckerChunk 203 63 63 25 266 48 31 cML_shapeUG203_63_63_25_48 rIL_shapeUG203_63_63_25_48 1014 26 199 6807289 454049338 = (8455273, 635245847) := by decide +kernel
private theorem shapeUG203_63_63_25_48_5 : pluckerChunk 203 63 63 25 266 48 31 cML_shapeUG203_63_63_25_48 rIL_shapeUG203_63_63_25_48 1014 26 173 8455273 635245847 = (9417793, 766072458) := by decide +kernel
private theorem shapeUG203_63_63_25_48_6 : pluckerChunk 203 63 63 25 266 48 31 cML_shapeUG203_63_63_25_48 rIL_shapeUG203_63_63_25_48 1014 26 147 9417793 766072458 = (9728064, 816226834) := by decide +kernel
private theorem shapeUG203_63_63_25_48_7 : pluckerChunk 203 63 63 25 266 48 31 cML_shapeUG203_63_63_25_48 rIL_shapeUG203_63_63_25_48 1014 26 121 9728064 816226834 = (9736024, 817719541) := by decide +kernel
private theorem shapeUG203_63_63_25_48_8 : pluckerChunk 203 63 63 25 266 48 31 cML_shapeUG203_63_63_25_48 rIL_shapeUG203_63_63_25_48 1014 26 95 9736024 817719541 = (9736024, 817719541) := by decide +kernel
private theorem shapeUG203_63_63_25_48_9 : pluckerChunk 203 63 63 25 266 48 31 cML_shapeUG203_63_63_25_48 rIL_shapeUG203_63_63_25_48 1014 26 69 9736024 817719541 = (9736024, 817719541) := by decide +kernel
private theorem shapeUG203_63_63_25_48_10 : pluckerChunk 203 63 63 25 266 48 31 cML_shapeUG203_63_63_25_48 rIL_shapeUG203_63_63_25_48 1014 26 43 9736024 817719541 = (9736024, 817719541) := by decide +kernel
private theorem shapeUG203_63_63_25_48_11 : pluckerChunk 203 63 63 25 266 48 31 cML_shapeUG203_63_63_25_48 rIL_shapeUG203_63_63_25_48 1014 26 17 9736024 817719541 = (9736024, 817719541) := by decide +kernel
private theorem shapeUG203_63_63_25_48_12 : pluckerChunk 203 63 63 25 266 48 31 cML_shapeUG203_63_63_25_48 rIL_shapeUG203_63_63_25_48 1014 17 0 9736024 817719541 = (9736024, 817719541) := by decide +kernel
theorem shapeUG203_63_63_25_48 : pluckerUGFast 203 63 63 25 266 48 = (9736024, 817719541) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG203_63_63_25_48 root_shapeUG203_63_63_25_48 cm_shapeUG203_63_63_25_48 rl_shapeUG203_63_63_25_48
  rw [show 63 + 266 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_63_63_25_48_0]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_63_63_25_48_1]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_63_63_25_48_2]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_63_63_25_48_3]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_63_63_25_48_4]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_63_63_25_48_5]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_63_63_25_48_6]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_63_63_25_48_7]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_63_63_25_48_8]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_63_63_25_48_9]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_63_63_25_48_10]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_63_63_25_48_11]
  exact shapeUG203_63_63_25_48_12

end Koala7000.MiddleBanks
