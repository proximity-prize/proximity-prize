import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats206_64_64_27 : triStatsFast 206 64 64 27 = (186200, 22059114, 7635278) := by decide +kernel

private theorem shapeRank151_206_64_64_27_0 : triRankChunk 151 64 64 27 70 137 0 = 499686 := by decide +kernel
private theorem shapeRank151_206_64_64_27_1 : triRankChunk 151 64 64 27 70 67 499686 = 4280761 := by decide +kernel
private theorem shapeRank151_206_64_64_27_2 : triRankChunk 151 64 64 27 67 0 4280761 = 8177927 := by decide +kernel
theorem shapeRank151_206_64_64_27 : triRankFastB 151 206 64 64 27 = 8177927 := by
  apply triRankFastB_of_chunk
  rw [show 206 + 1 = 70 + 137 by decide, triRankChunk_add, Nat.zero_add, shapeRank151_206_64_64_27_0]
  rw [show 137 = 70 + 67 by decide, triRankChunk_add, Nat.zero_add, shapeRank151_206_64_64_27_1]
  exact shapeRank151_206_64_64_27_2

private def cML_shapeUG206_64_64_27_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 686, 713, 739, 764, 788, 811, 833, 854, 874, 893, 911, 928, 944, 959, 973, 986, 998, 1009, 1019, 1028, 1036, 1043, 1049, 1054, 1058, 1061, 1063]
private def rIL_shapeUG206_64_64_27_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917, 952, 987, 1023, 1059]
private theorem cMF_shapeUG206_64_64_27_13 : cFastB 64 64 27 270 64 64 = 1064 := by decide +kernel
private theorem root_shapeUG206_64_64_27_13 : Nat.sqrt 1064 = 32 := by decide +kernel
private theorem cm_shapeUG206_64_64_27_13 : buildCMid 64 64 27 270 (nmin (206 + 1) 64) 0 = cML_shapeUG206_64_64_27_13 := by decide +kernel
private theorem rl_shapeUG206_64_64_27_13 : buildRInf 13 1064 200 1 = rIL_shapeUG206_64_64_27_13 := by decide +kernel
private theorem shapeUG206_64_64_27_13_0 : pluckerChunk 206 64 64 27 270 13 32 cML_shapeUG206_64_64_27_13 rIL_shapeUG206_64_64_27_13 1064 26 308 0 0 = (314454, 4977552) := by decide +kernel
private theorem shapeUG206_64_64_27_13_1 : pluckerChunk 206 64 64 27 270 13 32 cML_shapeUG206_64_64_27_13 rIL_shapeUG206_64_64_27_13 1064 26 282 314454 4977552 = (2167578, 39092145) := by decide +kernel
private theorem shapeUG206_64_64_27_13_2 : pluckerChunk 206 64 64 27 270 13 32 cML_shapeUG206_64_64_27_13 rIL_shapeUG206_64_64_27_13 1064 26 256 2167578 39092145 = (6051840, 132217719) := by decide +kernel
private theorem shapeUG206_64_64_27_13_3 : pluckerChunk 206 64 64 27 270 13 32 cML_shapeUG206_64_64_27_13 rIL_shapeUG206_64_64_27_13 1064 26 230 6051840 132217719 = (9657734, 292536214) := by decide +kernel
private theorem shapeUG206_64_64_27_13_4 : pluckerChunk 206 64 64 27 270 13 32 cML_shapeUG206_64_64_27_13 rIL_shapeUG206_64_64_27_13 1064 26 204 9657734 292536214 = (12548544, 495520034) := by decide +kernel
private theorem shapeUG206_64_64_27_13_5 : pluckerChunk 206 64 64 27 270 13 32 cML_shapeUG206_64_64_27_13 rIL_shapeUG206_64_64_27_13 1064 26 178 12548544 495520034 = (14720090, 704253910) := by decide +kernel
private theorem shapeUG206_64_64_27_13_6 : pluckerChunk 206 64 64 27 270 13 32 cML_shapeUG206_64_64_27_13 rIL_shapeUG206_64_64_27_13 1064 26 152 14720090 704253910 = (16172372, 881336114) := by decide +kernel
private theorem shapeUG206_64_64_27_13_7 : pluckerChunk 206 64 64 27 270 13 32 cML_shapeUG206_64_64_27_13 rIL_shapeUG206_64_64_27_13 1064 26 126 16172372 881336114 = (16908554, 989851152) := by decide +kernel
private theorem shapeUG206_64_64_27_13_8 : pluckerChunk 206 64 64 27 270 13 32 cML_shapeUG206_64_64_27_13 rIL_shapeUG206_64_64_27_13 1064 26 100 16908554 989851152 = (17072003, 1017966482) := by decide +kernel
private theorem shapeUG206_64_64_27_13_9 : pluckerChunk 206 64 64 27 270 13 32 cML_shapeUG206_64_64_27_13 rIL_shapeUG206_64_64_27_13 1064 26 74 17072003 1017966482 = (17072794, 1018123116) := by decide +kernel
private theorem shapeUG206_64_64_27_13_10 : pluckerChunk 206 64 64 27 270 13 32 cML_shapeUG206_64_64_27_13 rIL_shapeUG206_64_64_27_13 1064 26 48 17072794 1018123116 = (17072794, 1018123116) := by decide +kernel
private theorem shapeUG206_64_64_27_13_11 : pluckerChunk 206 64 64 27 270 13 32 cML_shapeUG206_64_64_27_13 rIL_shapeUG206_64_64_27_13 1064 26 22 17072794 1018123116 = (17072794, 1018123116) := by decide +kernel
private theorem shapeUG206_64_64_27_13_12 : pluckerChunk 206 64 64 27 270 13 32 cML_shapeUG206_64_64_27_13 rIL_shapeUG206_64_64_27_13 1064 22 0 17072794 1018123116 = (17072794, 1018123116) := by decide +kernel
theorem shapeUG206_64_64_27_13 : pluckerUGFast 206 64 64 27 270 13 = (17072794, 1018123116) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG206_64_64_27_13 root_shapeUG206_64_64_27_13 cm_shapeUG206_64_64_27_13 rl_shapeUG206_64_64_27_13
  rw [show 64 + 270 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_13_0]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_13_1]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_13_2]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_13_3]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_13_4]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_13_5]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_13_6]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_13_7]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_13_8]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_13_9]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_13_10]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_13_11]
  exact shapeUG206_64_64_27_13_12

private def cML_shapeUG206_64_64_27_46 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 686, 713, 739, 764, 788, 811, 833, 854, 874, 893, 911, 928, 944, 959, 973, 986, 998, 1009, 1019, 1028, 1036, 1043, 1049, 1054, 1058, 1061, 1063]
private def rIL_shapeUG206_64_64_27_46 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_shapeUG206_64_64_27_46 : cFastB 64 64 27 270 64 64 = 1064 := by decide +kernel
private theorem root_shapeUG206_64_64_27_46 : Nat.sqrt 1064 = 32 := by decide +kernel
private theorem cm_shapeUG206_64_64_27_46 : buildCMid 64 64 27 270 (nmin (206 + 1) 64) 0 = cML_shapeUG206_64_64_27_46 := by decide +kernel
private theorem rl_shapeUG206_64_64_27_46 : buildRInf 46 1064 200 1 = rIL_shapeUG206_64_64_27_46 := by decide +kernel
private theorem shapeUG206_64_64_27_46_0 : pluckerChunk 206 64 64 27 270 46 32 cML_shapeUG206_64_64_27_46 rIL_shapeUG206_64_64_27_46 1064 26 308 0 0 = (257397, 12569367) := by decide +kernel
private theorem shapeUG206_64_64_27_46_1 : pluckerChunk 206 64 64 27 270 46 32 cML_shapeUG206_64_64_27_46 rIL_shapeUG206_64_64_27_46 1064 26 282 257397 12569367 = (1746729, 89171691) := by decide +kernel
private theorem shapeUG206_64_64_27_46_2 : pluckerChunk 206 64 64 27 270 46 32 cML_shapeUG206_64_64_27_46 rIL_shapeUG206_64_64_27_46 1064 26 256 1746729 89171691 = (4767894, 263959492) := by decide +kernel
private theorem shapeUG206_64_64_27_46_3 : pluckerChunk 206 64 64 27 270 46 32 cML_shapeUG206_64_64_27_46 rIL_shapeUG206_64_64_27_46 1064 26 230 4767894 263959492 = (7371274, 474468206) := by decide +kernel
private theorem shapeUG206_64_64_27_46_4 : pluckerChunk 206 64 64 27 270 46 32 cML_shapeUG206_64_64_27_46 rIL_shapeUG206_64_64_27_46 1064 26 204 7371274 474468206 = (9255390, 675780616) := by decide +kernel
private theorem shapeUG206_64_64_27_46_5 : pluckerChunk 206 64 64 27 270 46 32 cML_shapeUG206_64_64_27_46 rIL_shapeUG206_64_64_27_46 1064 26 178 9255390 675780616 = (10420242, 830494988) := by decide +kernel
private theorem shapeUG206_64_64_27_46_6 : pluckerChunk 206 64 64 27 270 46 32 cML_shapeUG206_64_64_27_46 rIL_shapeUG206_64_64_27_46 1064 26 152 10420242 830494988 = (10880471, 903514245) := by decide +kernel
private theorem shapeUG206_64_64_27_46_7 : pluckerChunk 206 64 64 27 270 46 32 cML_shapeUG206_64_64_27_46 rIL_shapeUG206_64_64_27_46 1064 26 126 10880471 903514245 = (10912855, 909460807) := by decide +kernel
private theorem shapeUG206_64_64_27_46_8 : pluckerChunk 206 64 64 27 270 46 32 cML_shapeUG206_64_64_27_46 rIL_shapeUG206_64_64_27_46 1064 26 100 10912855 909460807 = (10912855, 909460807) := by decide +kernel
private theorem shapeUG206_64_64_27_46_9 : pluckerChunk 206 64 64 27 270 46 32 cML_shapeUG206_64_64_27_46 rIL_shapeUG206_64_64_27_46 1064 26 74 10912855 909460807 = (10912855, 909460807) := by decide +kernel
private theorem shapeUG206_64_64_27_46_10 : pluckerChunk 206 64 64 27 270 46 32 cML_shapeUG206_64_64_27_46 rIL_shapeUG206_64_64_27_46 1064 26 48 10912855 909460807 = (10912855, 909460807) := by decide +kernel
private theorem shapeUG206_64_64_27_46_11 : pluckerChunk 206 64 64 27 270 46 32 cML_shapeUG206_64_64_27_46 rIL_shapeUG206_64_64_27_46 1064 26 22 10912855 909460807 = (10912855, 909460807) := by decide +kernel
private theorem shapeUG206_64_64_27_46_12 : pluckerChunk 206 64 64 27 270 46 32 cML_shapeUG206_64_64_27_46 rIL_shapeUG206_64_64_27_46 1064 22 0 10912855 909460807 = (10912855, 909460807) := by decide +kernel
theorem shapeUG206_64_64_27_46 : pluckerUGFast 206 64 64 27 270 46 = (10912855, 909460807) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG206_64_64_27_46 root_shapeUG206_64_64_27_46 cm_shapeUG206_64_64_27_46 rl_shapeUG206_64_64_27_46
  rw [show 64 + 270 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_46_0]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_46_1]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_46_2]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_46_3]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_46_4]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_46_5]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_46_6]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_46_7]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_46_8]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_46_9]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_46_10]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_46_11]
  exact shapeUG206_64_64_27_46_12

private def cML_shapeUG206_64_64_27_47 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 686, 713, 739, 764, 788, 811, 833, 854, 874, 893, 911, 928, 944, 959, 973, 986, 998, 1009, 1019, 1028, 1036, 1043, 1049, 1054, 1058, 1061, 1063]
private def rIL_shapeUG206_64_64_27_47 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_shapeUG206_64_64_27_47 : cFastB 64 64 27 270 64 64 = 1064 := by decide +kernel
private theorem root_shapeUG206_64_64_27_47 : Nat.sqrt 1064 = 32 := by decide +kernel
private theorem cm_shapeUG206_64_64_27_47 : buildCMid 64 64 27 270 (nmin (206 + 1) 64) 0 = cML_shapeUG206_64_64_27_47 := by decide +kernel
private theorem rl_shapeUG206_64_64_27_47 : buildRInf 47 1064 200 1 = rIL_shapeUG206_64_64_27_47 := by decide +kernel
private theorem shapeUG206_64_64_27_47_0 : pluckerChunk 206 64 64 27 270 47 32 cML_shapeUG206_64_64_27_47 rIL_shapeUG206_64_64_27_47 1064 26 308 0 0 = (255668, 12740636) := by decide +kernel
private theorem shapeUG206_64_64_27_47_1 : pluckerChunk 206 64 64 27 270 47 32 cML_shapeUG206_64_64_27_47 rIL_shapeUG206_64_64_27_47 1064 26 282 255668 12740636 = (1733976, 90255651) := by decide +kernel
private theorem shapeUG206_64_64_27_47_2 : pluckerChunk 206 64 64 27 270 47 32 cML_shapeUG206_64_64_27_47 rIL_shapeUG206_64_64_27_47 1064 26 256 1733976 90255651 = (4729660, 266568724) := by decide +kernel
private theorem shapeUG206_64_64_27_47_3 : pluckerChunk 206 64 64 27 270 47 32 cML_shapeUG206_64_64_27_47 rIL_shapeUG206_64_64_27_47 1064 26 230 4729660 266568724 = (7305376, 477415334) := by decide +kernel
private theorem shapeUG206_64_64_27_47_4 : pluckerChunk 206 64 64 27 270 47 32 cML_shapeUG206_64_64_27_47 rIL_shapeUG206_64_64_27_47 1064 26 204 7305376 477415334 = (9161828, 677627112) := by decide +kernel
private theorem shapeUG206_64_64_27_47_5 : pluckerChunk 206 64 64 27 270 47 32 cML_shapeUG206_64_64_27_47 rIL_shapeUG206_64_64_27_47 1064 26 178 9161828 677627112 = (10299016, 829802309) := by decide +kernel
private theorem shapeUG206_64_64_27_47_6 : pluckerChunk 206 64 64 27 270 47 32 cML_shapeUG206_64_64_27_47 rIL_shapeUG206_64_64_27_47 1064 26 152 10299016 829802309 = (10734430, 899312763) := by decide +kernel
private theorem shapeUG206_64_64_27_47_7 : pluckerChunk 206 64 64 27 270 47 32 cML_shapeUG206_64_64_27_47 rIL_shapeUG206_64_64_27_47 1064 26 126 10734430 899312763 = (10761191, 904255700) := by decide +kernel
private theorem shapeUG206_64_64_27_47_8 : pluckerChunk 206 64 64 27 270 47 32 cML_shapeUG206_64_64_27_47 rIL_shapeUG206_64_64_27_47 1064 26 100 10761191 904255700 = (10761191, 904255700) := by decide +kernel
private theorem shapeUG206_64_64_27_47_9 : pluckerChunk 206 64 64 27 270 47 32 cML_shapeUG206_64_64_27_47 rIL_shapeUG206_64_64_27_47 1064 26 74 10761191 904255700 = (10761191, 904255700) := by decide +kernel
private theorem shapeUG206_64_64_27_47_10 : pluckerChunk 206 64 64 27 270 47 32 cML_shapeUG206_64_64_27_47 rIL_shapeUG206_64_64_27_47 1064 26 48 10761191 904255700 = (10761191, 904255700) := by decide +kernel
private theorem shapeUG206_64_64_27_47_11 : pluckerChunk 206 64 64 27 270 47 32 cML_shapeUG206_64_64_27_47 rIL_shapeUG206_64_64_27_47 1064 26 22 10761191 904255700 = (10761191, 904255700) := by decide +kernel
private theorem shapeUG206_64_64_27_47_12 : pluckerChunk 206 64 64 27 270 47 32 cML_shapeUG206_64_64_27_47 rIL_shapeUG206_64_64_27_47 1064 22 0 10761191 904255700 = (10761191, 904255700) := by decide +kernel
theorem shapeUG206_64_64_27_47 : pluckerUGFast 206 64 64 27 270 47 = (10761191, 904255700) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG206_64_64_27_47 root_shapeUG206_64_64_27_47 cm_shapeUG206_64_64_27_47 rl_shapeUG206_64_64_27_47
  rw [show 64 + 270 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_47_0]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_47_1]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_47_2]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_47_3]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_47_4]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_47_5]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_47_6]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_47_7]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_47_8]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_47_9]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_47_10]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, shapeUG206_64_64_27_47_11]
  exact shapeUG206_64_64_27_47_12

end Koala7000.MiddleBanks
