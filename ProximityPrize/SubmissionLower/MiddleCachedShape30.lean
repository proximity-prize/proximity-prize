import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats203_64_64_27 : triStatsFast 203 64 64 27 = (183008, 21404754, 7501004) := by decide +kernel

private theorem shapeRank149_203_64_64_27_0 : triRankChunk 149 64 64 27 70 134 0 = 522429 := by decide +kernel
private theorem shapeRank149_203_64_64_27_1 : triRankChunk 149 64 64 27 70 64 522429 = 4371129 := by decide +kernel
private theorem shapeRank149_203_64_64_27_2 : triRankChunk 149 64 64 27 64 0 4371129 = 7925687 := by decide +kernel
theorem shapeRank149_203_64_64_27 : triRankFastB 149 203 64 64 27 = 7925687 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 70 + 134 by decide, triRankChunk_add, Nat.zero_add, shapeRank149_203_64_64_27_0]
  rw [show 134 = 70 + 64 by decide, triRankChunk_add, Nat.zero_add, shapeRank149_203_64_64_27_1]
  exact shapeRank149_203_64_64_27_2

private def cML_shapeUG203_64_64_27_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 686, 713, 739, 764, 788, 811, 833, 854, 874, 893, 911, 928, 944, 959, 973, 986, 998, 1009, 1019, 1028, 1036, 1043, 1049, 1054, 1058, 1061, 1063]
private def rIL_shapeUG203_64_64_27_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917, 952, 987, 1023, 1059]
private theorem cMF_shapeUG203_64_64_27_13 : cFastB 64 64 27 267 64 64 = 1064 := by decide +kernel
private theorem root_shapeUG203_64_64_27_13 : Nat.sqrt 1064 = 32 := by decide +kernel
private theorem cm_shapeUG203_64_64_27_13 : buildCMid 64 64 27 267 (nmin (203 + 1) 64) 0 = cML_shapeUG203_64_64_27_13 := by decide +kernel
private theorem rl_shapeUG203_64_64_27_13 : buildRInf 13 1064 200 1 = rIL_shapeUG203_64_64_27_13 := by decide +kernel
private theorem shapeUG203_64_64_27_13_0 : pluckerChunk 203 64 64 27 267 13 32 cML_shapeUG203_64_64_27_13 rIL_shapeUG203_64_64_27_13 1064 26 305 0 0 = (309267, 4895526) := by decide +kernel
private theorem shapeUG203_64_64_27_13_1 : pluckerChunk 203 64 64 27 267 13 32 cML_shapeUG203_64_64_27_13 rIL_shapeUG203_64_64_27_13 1064 26 279 309267 4895526 = (2129319, 38404644) := by decide +kernel
private theorem shapeUG203_64_64_27_13_2 : pluckerChunk 203 64 64 27 267 13 32 cML_shapeUG203_64_64_27_13 rIL_shapeUG203_64_64_27_13 1064 26 253 2129319 38404644 = (5937138, 129708273) := by decide +kernel
private theorem shapeUG203_64_64_27_13_3 : pluckerChunk 203 64 64 27 267 13 32 cML_shapeUG203_64_64_27_13 rIL_shapeUG203_64_64_27_13 1064 26 227 5937138 129708273 = (9460040, 286320850) := by decide +kernel
private theorem shapeUG203_64_64_27_13_4 : pluckerChunk 203 64 64 27 267 13 32 cML_shapeUG203_64_64_27_13 rIL_shapeUG203_64_64_27_13 1064 26 201 9460040 286320850 = (12267858, 483453500) := by decide +kernel
private theorem shapeUG203_64_64_27_13_5 : pluckerChunk 203 64 64 27 267 13 32 cML_shapeUG203_64_64_27_13 rIL_shapeUG203_64_64_27_13 1064 26 175 12267858 483453500 = (14356412, 684178414) := by decide +kernel
private theorem shapeUG203_64_64_27_13_6 : pluckerChunk 203 64 64 27 267 13 32 cML_shapeUG203_64_64_27_13 rIL_shapeUG203_64_64_27_13 1064 26 149 14356412 684178414 = (15725702, 851093864) := by decide +kernel
private theorem shapeUG203_64_64_27_13_7 : pluckerChunk 203 64 64 27 267 13 32 cML_shapeUG203_64_64_27_13 rIL_shapeUG203_64_64_27_13 1064 26 123 15725702 851093864 = (16382274, 947805444) := by decide +kernel
private theorem shapeUG203_64_64_27_13_8 : pluckerChunk 203 64 64 27 267 13 32 cML_shapeUG203_64_64_27_13 rIL_shapeUG203_64_64_27_13 1064 26 97 16382274 947805444 = (16504786, 968834553) := by decide +kernel
private theorem shapeUG203_64_64_27_13_9 : pluckerChunk 203 64 64 27 267 13 32 cML_shapeUG203_64_64_27_13 rIL_shapeUG203_64_64_27_13 1064 26 71 16504786 968834553 = (16504837, 968844736) := by decide +kernel
private theorem shapeUG203_64_64_27_13_10 : pluckerChunk 203 64 64 27 267 13 32 cML_shapeUG203_64_64_27_13 rIL_shapeUG203_64_64_27_13 1064 26 45 16504837 968844736 = (16504837, 968844736) := by decide +kernel
private theorem shapeUG203_64_64_27_13_11 : pluckerChunk 203 64 64 27 267 13 32 cML_shapeUG203_64_64_27_13 rIL_shapeUG203_64_64_27_13 1064 26 19 16504837 968844736 = (16504837, 968844736) := by decide +kernel
private theorem shapeUG203_64_64_27_13_12 : pluckerChunk 203 64 64 27 267 13 32 cML_shapeUG203_64_64_27_13 rIL_shapeUG203_64_64_27_13 1064 19 0 16504837 968844736 = (16504837, 968844736) := by decide +kernel
theorem shapeUG203_64_64_27_13 : pluckerUGFast 203 64 64 27 267 13 = (16504837, 968844736) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG203_64_64_27_13 root_shapeUG203_64_64_27_13 cm_shapeUG203_64_64_27_13 rl_shapeUG203_64_64_27_13
  rw [show 64 + 267 = 26 + 305 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_13_0]
  rw [show 305 = 26 + 279 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_13_1]
  rw [show 279 = 26 + 253 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_13_2]
  rw [show 253 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_13_3]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_13_4]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_13_5]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_13_6]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_13_7]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_13_8]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_13_9]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_13_10]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_13_11]
  exact shapeUG203_64_64_27_13_12

private def cML_shapeUG203_64_64_27_46 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 686, 713, 739, 764, 788, 811, 833, 854, 874, 893, 911, 928, 944, 959, 973, 986, 998, 1009, 1019, 1028, 1036, 1043, 1049, 1054, 1058, 1061, 1063]
private def rIL_shapeUG203_64_64_27_46 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_shapeUG203_64_64_27_46 : cFastB 64 64 27 267 64 64 = 1064 := by decide +kernel
private theorem root_shapeUG203_64_64_27_46 : Nat.sqrt 1064 = 32 := by decide +kernel
private theorem cm_shapeUG203_64_64_27_46 : buildCMid 64 64 27 267 (nmin (203 + 1) 64) 0 = cML_shapeUG203_64_64_27_46 := by decide +kernel
private theorem rl_shapeUG203_64_64_27_46 : buildRInf 46 1064 200 1 = rIL_shapeUG203_64_64_27_46 := by decide +kernel
private theorem shapeUG203_64_64_27_46_0 : pluckerChunk 203 64 64 27 267 46 32 cML_shapeUG203_64_64_27_46 rIL_shapeUG203_64_64_27_46 1064 26 305 0 0 = (252210, 12316170) := by decide +kernel
private theorem shapeUG203_64_64_27_46_1 : pluckerChunk 203 64 64 27 267 46 32 cML_shapeUG203_64_64_27_46 rIL_shapeUG203_64_64_27_46 1064 26 279 252210 12316170 = (1708470, 87221643) := by decide +kernel
private theorem shapeUG203_64_64_27_46_2 : pluckerChunk 203 64 64 27 267 46 32 cML_shapeUG203_64_64_27_46 rIL_shapeUG203_64_64_27_46 1064 26 253 1708470 87221643 = (4653192, 257598208) := by decide +kernel
private theorem shapeUG203_64_64_27_46_3 : pluckerChunk 203 64 64 27 267 46 32 cML_shapeUG203_64_64_27_46 rIL_shapeUG203_64_64_27_46 1064 26 227 4653192 257598208 = (7173580, 461393462) := by decide +kernel
private theorem shapeUG203_64_64_27_46_4 : pluckerChunk 203 64 64 27 267 46 32 cML_shapeUG203_64_64_27_46 rIL_shapeUG203_64_64_27_46 1064 26 201 7173580 461393462 = (8974704, 653834620) := by decide +kernel
private theorem shapeUG203_64_64_27_46_5 : pluckerChunk 203 64 64 27 267 46 32 cML_shapeUG203_64_64_27_46 rIL_shapeUG203_64_64_27_46 1064 26 175 8974704 653834620 = (10056564, 797519828) := by decide +kernel
private theorem shapeUG203_64_64_27_46_6 : pluckerChunk 203 64 64 27 267 46 32 cML_shapeUG203_64_64_27_46 rIL_shapeUG203_64_64_27_46 1064 26 149 10056564 797519828 = (10443574, 858900785) := by decide +kernel
private theorem shapeUG203_64_64_27_46_7 : pluckerChunk 203 64 64 27 267 46 32 cML_shapeUG203_64_64_27_46 rIL_shapeUG203_64_64_27_46 1064 26 123 10443574 858900785 = (10461055, 862116257) := by decide +kernel
private theorem shapeUG203_64_64_27_46_8 : pluckerChunk 203 64 64 27 267 46 32 cML_shapeUG203_64_64_27_46 rIL_shapeUG203_64_64_27_46 1064 26 97 10461055 862116257 = (10461055, 862116257) := by decide +kernel
private theorem shapeUG203_64_64_27_46_9 : pluckerChunk 203 64 64 27 267 46 32 cML_shapeUG203_64_64_27_46 rIL_shapeUG203_64_64_27_46 1064 26 71 10461055 862116257 = (10461055, 862116257) := by decide +kernel
private theorem shapeUG203_64_64_27_46_10 : pluckerChunk 203 64 64 27 267 46 32 cML_shapeUG203_64_64_27_46 rIL_shapeUG203_64_64_27_46 1064 26 45 10461055 862116257 = (10461055, 862116257) := by decide +kernel
private theorem shapeUG203_64_64_27_46_11 : pluckerChunk 203 64 64 27 267 46 32 cML_shapeUG203_64_64_27_46 rIL_shapeUG203_64_64_27_46 1064 26 19 10461055 862116257 = (10461055, 862116257) := by decide +kernel
private theorem shapeUG203_64_64_27_46_12 : pluckerChunk 203 64 64 27 267 46 32 cML_shapeUG203_64_64_27_46 rIL_shapeUG203_64_64_27_46 1064 19 0 10461055 862116257 = (10461055, 862116257) := by decide +kernel
theorem shapeUG203_64_64_27_46 : pluckerUGFast 203 64 64 27 267 46 = (10461055, 862116257) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG203_64_64_27_46 root_shapeUG203_64_64_27_46 cm_shapeUG203_64_64_27_46 rl_shapeUG203_64_64_27_46
  rw [show 64 + 267 = 26 + 305 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_46_0]
  rw [show 305 = 26 + 279 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_46_1]
  rw [show 279 = 26 + 253 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_46_2]
  rw [show 253 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_46_3]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_46_4]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_46_5]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_46_6]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_46_7]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_46_8]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_46_9]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_46_10]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_46_11]
  exact shapeUG203_64_64_27_46_12

private def cML_shapeUG203_64_64_27_48 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 686, 713, 739, 764, 788, 811, 833, 854, 874, 893, 911, 928, 944, 959, 973, 986, 998, 1009, 1019, 1028, 1036, 1043, 1049, 1054, 1058, 1061, 1063]
private def rIL_shapeUG203_64_64_27_48 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_shapeUG203_64_64_27_48 : cFastB 64 64 27 267 64 64 = 1064 := by decide +kernel
private theorem root_shapeUG203_64_64_27_48 : Nat.sqrt 1064 = 32 := by decide +kernel
private theorem cm_shapeUG203_64_64_27_48 : buildCMid 64 64 27 267 (nmin (203 + 1) 64) 0 = cML_shapeUG203_64_64_27_48 := by decide +kernel
private theorem rl_shapeUG203_64_64_27_48 : buildRInf 48 1064 200 1 = rIL_shapeUG203_64_64_27_48 := by decide +kernel
private theorem shapeUG203_64_64_27_48_0 : pluckerChunk 203 64 64 27 267 48 32 cML_shapeUG203_64_64_27_48 rIL_shapeUG203_64_64_27_48 1064 26 305 0 0 = (248752, 12644876) := by decide +kernel
private theorem shapeUG203_64_64_27_48_1 : pluckerChunk 203 64 64 27 267 48 32 cML_shapeUG203_64_64_27_48 rIL_shapeUG203_64_64_27_48 1064 26 279 248752 12644876 = (1682964, 89287539) := by decide +kernel
private theorem shapeUG203_64_64_27_48_2 : pluckerChunk 203 64 64 27 267 48 32 cML_shapeUG203_64_64_27_48 rIL_shapeUG203_64_64_27_48 1064 26 253 1682964 89287539 = (4576724, 262510800) := by decide +kernel
private theorem shapeUG203_64_64_27_48_3 : pluckerChunk 203 64 64 27 267 48 32 cML_shapeUG203_64_64_27_48 rIL_shapeUG203_64_64_27_48 1064 26 227 4576724 262510800 = (7041784, 466760534) := by decide +kernel
private theorem shapeUG203_64_64_27_48_4 : pluckerChunk 203 64 64 27 267 48 32 cML_shapeUG203_64_64_27_48 rIL_shapeUG203_64_64_27_48 1064 26 201 7041784 466760534 = (8787580, 656779116) := by decide +kernel
private theorem shapeUG203_64_64_27_48_5 : pluckerChunk 203 64 64 27 267 48 32 cML_shapeUG203_64_64_27_48 rIL_shapeUG203_64_64_27_48 1064 26 175 8787580 656779116 = (9814112, 795164356) := by decide +kernel
private theorem shapeUG203_64_64_27_48_6 : pluckerChunk 203 64 64 27 267 48 32 cML_shapeUG203_64_64_27_48 rIL_shapeUG203_64_64_27_48 1064 26 149 9814112 795164356 = (10154595, 849829383) := by decide +kernel
private theorem shapeUG203_64_64_27_48_7 : pluckerChunk 203 64 64 27 267 48 32 cML_shapeUG203_64_64_27_48 rIL_shapeUG203_64_64_27_48 1064 26 123 10154595 849829383 = (10165175, 851800387) := by decide +kernel
private theorem shapeUG203_64_64_27_48_8 : pluckerChunk 203 64 64 27 267 48 32 cML_shapeUG203_64_64_27_48 rIL_shapeUG203_64_64_27_48 1064 26 97 10165175 851800387 = (10165175, 851800387) := by decide +kernel
private theorem shapeUG203_64_64_27_48_9 : pluckerChunk 203 64 64 27 267 48 32 cML_shapeUG203_64_64_27_48 rIL_shapeUG203_64_64_27_48 1064 26 71 10165175 851800387 = (10165175, 851800387) := by decide +kernel
private theorem shapeUG203_64_64_27_48_10 : pluckerChunk 203 64 64 27 267 48 32 cML_shapeUG203_64_64_27_48 rIL_shapeUG203_64_64_27_48 1064 26 45 10165175 851800387 = (10165175, 851800387) := by decide +kernel
private theorem shapeUG203_64_64_27_48_11 : pluckerChunk 203 64 64 27 267 48 32 cML_shapeUG203_64_64_27_48 rIL_shapeUG203_64_64_27_48 1064 26 19 10165175 851800387 = (10165175, 851800387) := by decide +kernel
private theorem shapeUG203_64_64_27_48_12 : pluckerChunk 203 64 64 27 267 48 32 cML_shapeUG203_64_64_27_48 rIL_shapeUG203_64_64_27_48 1064 19 0 10165175 851800387 = (10165175, 851800387) := by decide +kernel
theorem shapeUG203_64_64_27_48 : pluckerUGFast 203 64 64 27 267 48 = (10165175, 851800387) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG203_64_64_27_48 root_shapeUG203_64_64_27_48 cm_shapeUG203_64_64_27_48 rl_shapeUG203_64_64_27_48
  rw [show 64 + 267 = 26 + 305 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_48_0]
  rw [show 305 = 26 + 279 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_48_1]
  rw [show 279 = 26 + 253 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_48_2]
  rw [show 253 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_48_3]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_48_4]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_48_5]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_48_6]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_48_7]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_48_8]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_48_9]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_48_10]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_48_11]
  exact shapeUG203_64_64_27_48_12

private def cML_shapeUG203_64_64_27_51 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 686, 713, 739, 764, 788, 811, 833, 854, 874, 893, 911, 928, 944, 959, 973, 986, 998, 1009, 1019, 1028, 1036, 1043, 1049, 1054, 1058, 1061, 1063]
private def rIL_shapeUG203_64_64_27_51 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_shapeUG203_64_64_27_51 : cFastB 64 64 27 267 64 64 = 1064 := by decide +kernel
private theorem root_shapeUG203_64_64_27_51 : Nat.sqrt 1064 = 32 := by decide +kernel
private theorem cm_shapeUG203_64_64_27_51 : buildCMid 64 64 27 267 (nmin (203 + 1) 64) 0 = cML_shapeUG203_64_64_27_51 := by decide +kernel
private theorem rl_shapeUG203_64_64_27_51 : buildRInf 51 1064 200 1 = rIL_shapeUG203_64_64_27_51 := by decide +kernel
private theorem shapeUG203_64_64_27_51_0 : pluckerChunk 203 64 64 27 267 51 32 cML_shapeUG203_64_64_27_51 rIL_shapeUG203_64_64_27_51 1064 26 305 0 0 = (243565, 13112000) := by decide +kernel
private theorem shapeUG203_64_64_27_51_1 : pluckerChunk 203 64 64 27 267 51 32 cML_shapeUG203_64_64_27_51 rIL_shapeUG203_64_64_27_51 1064 26 279 243565 13112000 = (1644705, 92195088) := by decide +kernel
private theorem shapeUG203_64_64_27_51_2 : pluckerChunk 203 64 64 27 267 51 32 cML_shapeUG203_64_64_27_51 rIL_shapeUG203_64_64_27_51 1064 26 253 1644705 92195088 = (4462022, 269306178) := by decide +kernel
private theorem shapeUG203_64_64_27_51_3 : pluckerChunk 203 64 64 27 267 51 32 cML_shapeUG203_64_64_27_51 rIL_shapeUG203_64_64_27_51 1064 26 227 4462022 269306178 = (6844090, 473822672) := by decide +kernel
private theorem shapeUG203_64_64_27_51_4 : pluckerChunk 203 64 64 27 267 51 32 cML_shapeUG203_64_64_27_51 rIL_shapeUG203_64_64_27_51 1064 26 201 6844090 473822672 = (8506894, 659792430) := by decide +kernel
private theorem shapeUG203_64_64_27_51_5 : pluckerChunk 203 64 64 27 267 51 32 cML_shapeUG203_64_64_27_51 rIL_shapeUG203_64_64_27_51 1064 26 175 8506894 659792430 = (9450450, 789814138) := by decide +kernel
private theorem shapeUG203_64_64_27_51_6 : pluckerChunk 203 64 64 27 267 51 32 cML_shapeUG203_64_64_27_51 rIL_shapeUG203_64_64_27_51 1064 26 149 9450450 789814138 = (9725335, 834740864) := by decide +kernel
private theorem shapeUG203_64_64_27_51_7 : pluckerChunk 203 64 64 27 267 51 32 cML_shapeUG203_64_64_27_51 rIL_shapeUG203_64_64_27_51 1064 26 123 9725335 834740864 = (9729335, 835501322) := by decide +kernel
private theorem shapeUG203_64_64_27_51_8 : pluckerChunk 203 64 64 27 267 51 32 cML_shapeUG203_64_64_27_51 rIL_shapeUG203_64_64_27_51 1064 26 97 9729335 835501322 = (9729335, 835501322) := by decide +kernel
private theorem shapeUG203_64_64_27_51_9 : pluckerChunk 203 64 64 27 267 51 32 cML_shapeUG203_64_64_27_51 rIL_shapeUG203_64_64_27_51 1064 26 71 9729335 835501322 = (9729335, 835501322) := by decide +kernel
private theorem shapeUG203_64_64_27_51_10 : pluckerChunk 203 64 64 27 267 51 32 cML_shapeUG203_64_64_27_51 rIL_shapeUG203_64_64_27_51 1064 26 45 9729335 835501322 = (9729335, 835501322) := by decide +kernel
private theorem shapeUG203_64_64_27_51_11 : pluckerChunk 203 64 64 27 267 51 32 cML_shapeUG203_64_64_27_51 rIL_shapeUG203_64_64_27_51 1064 26 19 9729335 835501322 = (9729335, 835501322) := by decide +kernel
private theorem shapeUG203_64_64_27_51_12 : pluckerChunk 203 64 64 27 267 51 32 cML_shapeUG203_64_64_27_51 rIL_shapeUG203_64_64_27_51 1064 19 0 9729335 835501322 = (9729335, 835501322) := by decide +kernel
theorem shapeUG203_64_64_27_51 : pluckerUGFast 203 64 64 27 267 51 = (9729335, 835501322) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG203_64_64_27_51 root_shapeUG203_64_64_27_51 cm_shapeUG203_64_64_27_51 rl_shapeUG203_64_64_27_51
  rw [show 64 + 267 = 26 + 305 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_51_0]
  rw [show 305 = 26 + 279 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_51_1]
  rw [show 279 = 26 + 253 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_51_2]
  rw [show 253 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_51_3]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_51_4]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_51_5]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_51_6]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_51_7]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_51_8]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_51_9]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_51_10]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, shapeUG203_64_64_27_51_11]
  exact shapeUG203_64_64_27_51_12

end Koala7000.MiddleBanks
