import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats202_63_63_27 : triStatsFast 202 63 63 27 = (177674, 20650588, 7182966) := by decide +kernel

private theorem shapeRank148_202_63_63_27_0 : triRankChunk 148 63 63 27 70 133 0 = 498645 := by decide +kernel
private theorem shapeRank148_202_63_63_27_1 : triRankChunk 148 63 63 27 70 63 498645 = 4241869 := by decide +kernel
private theorem shapeRank148_202_63_63_27_2 : triRankChunk 148 63 63 27 63 0 4241869 = 7638913 := by decide +kernel
theorem shapeRank148_202_63_63_27 : triRankFastB 148 202 63 63 27 = 7638913 := by
  apply triRankFastB_of_chunk
  rw [show 202 + 1 = 70 + 133 by decide, triRankChunk_add, Nat.zero_add, shapeRank148_202_63_63_27_0]
  rw [show 133 = 70 + 63 by decide, triRankChunk_add, Nat.zero_add, shapeRank148_202_63_63_27_1]
  exact shapeRank148_202_63_63_27_2

private def cML_shapeUG202_63_63_27_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 685, 711, 736, 760, 783, 805, 826, 846, 865, 883, 900, 916, 931, 945, 958, 970, 981, 991, 1000, 1008, 1015, 1021, 1026, 1030, 1033, 1035]
private def rIL_shapeUG202_63_63_27_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917, 952, 987, 1023]
private theorem cMF_shapeUG202_63_63_27_13 : cFastB 63 63 27 265 63 63 = 1036 := by decide +kernel
private theorem root_shapeUG202_63_63_27_13 : Nat.sqrt 1036 = 32 := by decide +kernel
private theorem cm_shapeUG202_63_63_27_13 : buildCMid 63 63 27 265 (nmin (202 + 1) 63) 0 = cML_shapeUG202_63_63_27_13 := by decide +kernel
private theorem rl_shapeUG202_63_63_27_13 : buildRInf 13 1036 200 1 = rIL_shapeUG202_63_63_27_13 := by decide +kernel
private theorem shapeUG202_63_63_27_13_0 : pluckerChunk 202 63 63 27 265 13 32 cML_shapeUG202_63_63_27_13 rIL_shapeUG202_63_63_27_13 1036 26 302 0 0 = (307538, 4868184) := by decide +kernel
private theorem shapeUG202_63_63_27_13_1 : pluckerChunk 202 63 63 27 265 13 32 cML_shapeUG202_63_63_27_13 rIL_shapeUG202_63_63_27_13 1036 26 276 307538 4868184 = (2116566, 38175477) := by decide +kernel
private theorem shapeUG202_63_63_27_13_2 : pluckerChunk 202 63 63 27 265 13 32 cML_shapeUG202_63_63_27_13 rIL_shapeUG202_63_63_27_13 1036 26 250 2116566 38175477 = (5839489, 128681853) := by decide +kernel
private theorem shapeUG202_63_63_27_13_3 : pluckerChunk 202 63 63 27 265 13 32 cML_shapeUG202_63_63_27_13 rIL_shapeUG202_63_63_27_13 1036 26 224 5839489 128681853 = (9231395, 282533904) := by decide +kernel
private theorem shapeUG202_63_63_27_13_4 : pluckerChunk 202 63 63 27 265 13 32 cML_shapeUG202_63_63_27_13 rIL_shapeUG202_63_63_27_13 1036 26 198 9231395 282533904 = (11925879, 474273920) := by decide +kernel
private theorem shapeUG202_63_63_27_13_5 : pluckerChunk 202 63 63 27 265 13 32 cML_shapeUG202_63_63_27_13 rIL_shapeUG202_63_63_27_13 1036 26 172 11925879 474273920 = (13920027, 667810744) := by decide +kernel
private theorem shapeUG202_63_63_27_13_6 : pluckerChunk 202 63 63 27 265 13 32 cML_shapeUG202_63_63_27_13 rIL_shapeUG202_63_63_27_13 1036 26 146 13920027 667810744 = (15213839, 826726904) := by decide +kernel
private theorem shapeUG202_63_63_27_13_7 : pluckerChunk 202 63 63 27 265 13 32 cML_shapeUG202_63_63_27_13 rIL_shapeUG202_63_63_27_13 1036 26 120 15213839 826726904 = (15815425, 915861725) := by decide +kernel
private theorem shapeUG202_63_63_27_13_8 : pluckerChunk 202 63 63 27 265 13 32 cML_shapeUG202_63_63_27_13 rIL_shapeUG202_63_63_27_13 1036 26 94 15815425 915861725 = (15915824, 933157816) := by decide +kernel
private theorem shapeUG202_63_63_27_13_9 : pluckerChunk 202 63 63 27 265 13 32 cML_shapeUG202_63_63_27_13 rIL_shapeUG202_63_63_27_13 1036 26 68 15915824 933157816 = (15915824, 933157816) := by decide +kernel
private theorem shapeUG202_63_63_27_13_10 : pluckerChunk 202 63 63 27 265 13 32 cML_shapeUG202_63_63_27_13 rIL_shapeUG202_63_63_27_13 1036 26 42 15915824 933157816 = (15915824, 933157816) := by decide +kernel
private theorem shapeUG202_63_63_27_13_11 : pluckerChunk 202 63 63 27 265 13 32 cML_shapeUG202_63_63_27_13 rIL_shapeUG202_63_63_27_13 1036 26 16 15915824 933157816 = (15915824, 933157816) := by decide +kernel
private theorem shapeUG202_63_63_27_13_12 : pluckerChunk 202 63 63 27 265 13 32 cML_shapeUG202_63_63_27_13 rIL_shapeUG202_63_63_27_13 1036 16 0 15915824 933157816 = (15915824, 933157816) := by decide +kernel
theorem shapeUG202_63_63_27_13 : pluckerUGFast 202 63 63 27 265 13 = (15915824, 933157816) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG202_63_63_27_13 root_shapeUG202_63_63_27_13 cm_shapeUG202_63_63_27_13 rl_shapeUG202_63_63_27_13
  rw [show 63 + 265 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_13_0]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_13_1]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_13_2]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_13_3]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_13_4]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_13_5]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_13_6]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_13_7]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_13_8]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_13_9]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_13_10]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_13_11]
  exact shapeUG202_63_63_27_13_12

private def cML_shapeUG202_63_63_27_46 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 685, 711, 736, 760, 783, 805, 826, 846, 865, 883, 900, 916, 931, 945, 958, 970, 981, 991, 1000, 1008, 1015, 1021, 1026, 1030, 1033, 1035]
private def rIL_shapeUG202_63_63_27_46 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_shapeUG202_63_63_27_46 : cFastB 63 63 27 265 63 63 = 1036 := by decide +kernel
private theorem root_shapeUG202_63_63_27_46 : Nat.sqrt 1036 = 32 := by decide +kernel
private theorem cm_shapeUG202_63_63_27_46 : buildCMid 63 63 27 265 (nmin (202 + 1) 63) 0 = cML_shapeUG202_63_63_27_46 := by decide +kernel
private theorem rl_shapeUG202_63_63_27_46 : buildRInf 46 1036 200 1 = rIL_shapeUG202_63_63_27_46 := by decide +kernel
private theorem shapeUG202_63_63_27_46_0 : pluckerChunk 202 63 63 27 265 46 32 cML_shapeUG202_63_63_27_46 rIL_shapeUG202_63_63_27_46 1036 26 302 0 0 = (250481, 12231771) := by decide +kernel
private theorem shapeUG202_63_63_27_46_1 : pluckerChunk 202 63 63 27 265 46 32 cML_shapeUG202_63_63_27_46 rIL_shapeUG202_63_63_27_46 1036 26 276 250481 12231771 = (1695717, 86571627) := by decide +kernel
private theorem shapeUG202_63_63_27_46_2 : pluckerChunk 202 63 63 27 265 46 32 cML_shapeUG202_63_63_27_46 rIL_shapeUG202_63_63_27_46 1036 26 250 1695717 86571627 = (4566775, 253851367) := by decide +kernel
private theorem shapeUG202_63_63_27_46_3 : pluckerChunk 202 63 63 27 265 46 32 cML_shapeUG202_63_63_27_46 rIL_shapeUG202_63_63_27_46 1036 26 224 4566775 253851367 = (6984879, 451339151) := by decide +kernel
private theorem shapeUG202_63_63_27_46_4 : pluckerChunk 202 63 63 27 265 46 32 cML_shapeUG202_63_63_27_46 rIL_shapeUG202_63_63_27_46 1036 26 198 6984879 451339151 = (8702647, 636251983) := by decide +kernel
private theorem shapeUG202_63_63_27_46_5 : pluckerChunk 202 63 63 27 265 46 32 cML_shapeUG202_63_63_27_46 rIL_shapeUG202_63_63_27_46 1036 26 172 8702647 636251983 = (9720079, 772172139) := by decide +kernel
private theorem shapeUG202_63_63_27_46_6 : pluckerChunk 202 63 63 27 265 46 32 cML_shapeUG202_63_63_27_46 rIL_shapeUG202_63_63_27_46 1036 26 146 9720079 772172139 = (10065736, 827225902) := by decide +kernel
private theorem shapeUG202_63_63_27_46_7 : pluckerChunk 202 63 63 27 265 46 32 cML_shapeUG202_63_63_27_46 rIL_shapeUG202_63_63_27_46 1036 26 120 10065736 827225902 = (10077640, 829425515) := by decide +kernel
private theorem shapeUG202_63_63_27_46_8 : pluckerChunk 202 63 63 27 265 46 32 cML_shapeUG202_63_63_27_46 rIL_shapeUG202_63_63_27_46 1036 26 94 10077640 829425515 = (10077640, 829425515) := by decide +kernel
private theorem shapeUG202_63_63_27_46_9 : pluckerChunk 202 63 63 27 265 46 32 cML_shapeUG202_63_63_27_46 rIL_shapeUG202_63_63_27_46 1036 26 68 10077640 829425515 = (10077640, 829425515) := by decide +kernel
private theorem shapeUG202_63_63_27_46_10 : pluckerChunk 202 63 63 27 265 46 32 cML_shapeUG202_63_63_27_46 rIL_shapeUG202_63_63_27_46 1036 26 42 10077640 829425515 = (10077640, 829425515) := by decide +kernel
private theorem shapeUG202_63_63_27_46_11 : pluckerChunk 202 63 63 27 265 46 32 cML_shapeUG202_63_63_27_46 rIL_shapeUG202_63_63_27_46 1036 26 16 10077640 829425515 = (10077640, 829425515) := by decide +kernel
private theorem shapeUG202_63_63_27_46_12 : pluckerChunk 202 63 63 27 265 46 32 cML_shapeUG202_63_63_27_46 rIL_shapeUG202_63_63_27_46 1036 16 0 10077640 829425515 = (10077640, 829425515) := by decide +kernel
theorem shapeUG202_63_63_27_46 : pluckerUGFast 202 63 63 27 265 46 = (10077640, 829425515) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG202_63_63_27_46 root_shapeUG202_63_63_27_46 cm_shapeUG202_63_63_27_46 rl_shapeUG202_63_63_27_46
  rw [show 63 + 265 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_46_0]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_46_1]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_46_2]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_46_3]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_46_4]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_46_5]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_46_6]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_46_7]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_46_8]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_46_9]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_46_10]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_46_11]
  exact shapeUG202_63_63_27_46_12

private def cML_shapeUG202_63_63_27_48 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 685, 711, 736, 760, 783, 805, 826, 846, 865, 883, 900, 916, 931, 945, 958, 970, 981, 991, 1000, 1008, 1015, 1021, 1026, 1030, 1033, 1035]
private def rIL_shapeUG202_63_63_27_48 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_shapeUG202_63_63_27_48 : cFastB 63 63 27 265 63 63 = 1036 := by decide +kernel
private theorem root_shapeUG202_63_63_27_48 : Nat.sqrt 1036 = 32 := by decide +kernel
private theorem cm_shapeUG202_63_63_27_48 : buildCMid 63 63 27 265 (nmin (202 + 1) 63) 0 = cML_shapeUG202_63_63_27_48 := by decide +kernel
private theorem rl_shapeUG202_63_63_27_48 : buildRInf 48 1036 200 1 = rIL_shapeUG202_63_63_27_48 := by decide +kernel
private theorem shapeUG202_63_63_27_48_0 : pluckerChunk 202 63 63 27 265 48 32 cML_shapeUG202_63_63_27_48 rIL_shapeUG202_63_63_27_48 1036 26 302 0 0 = (247023, 12557019) := by decide +kernel
private theorem shapeUG202_63_63_27_48_1 : pluckerChunk 202 63 63 27 265 48 32 cML_shapeUG202_63_63_27_48 rIL_shapeUG202_63_63_27_48 1036 26 276 247023 12557019 = (1670211, 88612017) := by decide +kernel
private theorem shapeUG202_63_63_27_48_2 : pluckerChunk 202 63 63 27 265 48 32 cML_shapeUG202_63_63_27_48 rIL_shapeUG202_63_63_27_48 1036 26 250 1670211 88612017 = (4491091, 258615887) := by decide +kernel
private theorem shapeUG202_63_63_27_48_3 : pluckerChunk 202 63 63 27 265 48 32 cML_shapeUG202_63_63_27_48 rIL_shapeUG202_63_63_27_48 1036 26 224 4491091 258615887 = (6855323, 456429295) := by decide +kernel
private theorem shapeUG202_63_63_27_48_4 : pluckerChunk 202 63 63 27 265 48 32 cML_shapeUG202_63_63_27_48 rIL_shapeUG202_63_63_27_48 1036 26 198 6855323 456429295 = (8519219, 638866407) := by decide +kernel
private theorem shapeUG202_63_63_27_48_5 : pluckerChunk 202 63 63 27 265 48 32 cML_shapeUG202_63_63_27_48 rIL_shapeUG202_63_63_27_48 1036 26 172 8519219 638866407 = (9482780, 769509108) := by decide +kernel
private theorem shapeUG202_63_63_27_48_6 : pluckerChunk 202 63 63 27 265 48 32 cML_shapeUG202_63_63_27_48 rIL_shapeUG202_63_63_27_48 1036 26 146 9482780 769509108 = (9784419, 818133118) := by decide +kernel
private theorem shapeUG202_63_63_27_48_7 : pluckerChunk 202 63 63 27 265 48 32 cML_shapeUG202_63_63_27_48 rIL_shapeUG202_63_63_27_48 1036 26 120 9784419 818133118 = (9791084, 819381019) := by decide +kernel
private theorem shapeUG202_63_63_27_48_8 : pluckerChunk 202 63 63 27 265 48 32 cML_shapeUG202_63_63_27_48 rIL_shapeUG202_63_63_27_48 1036 26 94 9791084 819381019 = (9791084, 819381019) := by decide +kernel
private theorem shapeUG202_63_63_27_48_9 : pluckerChunk 202 63 63 27 265 48 32 cML_shapeUG202_63_63_27_48 rIL_shapeUG202_63_63_27_48 1036 26 68 9791084 819381019 = (9791084, 819381019) := by decide +kernel
private theorem shapeUG202_63_63_27_48_10 : pluckerChunk 202 63 63 27 265 48 32 cML_shapeUG202_63_63_27_48 rIL_shapeUG202_63_63_27_48 1036 26 42 9791084 819381019 = (9791084, 819381019) := by decide +kernel
private theorem shapeUG202_63_63_27_48_11 : pluckerChunk 202 63 63 27 265 48 32 cML_shapeUG202_63_63_27_48 rIL_shapeUG202_63_63_27_48 1036 26 16 9791084 819381019 = (9791084, 819381019) := by decide +kernel
private theorem shapeUG202_63_63_27_48_12 : pluckerChunk 202 63 63 27 265 48 32 cML_shapeUG202_63_63_27_48 rIL_shapeUG202_63_63_27_48 1036 16 0 9791084 819381019 = (9791084, 819381019) := by decide +kernel
theorem shapeUG202_63_63_27_48 : pluckerUGFast 202 63 63 27 265 48 = (9791084, 819381019) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG202_63_63_27_48 root_shapeUG202_63_63_27_48 cm_shapeUG202_63_63_27_48 rl_shapeUG202_63_63_27_48
  rw [show 63 + 265 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_48_0]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_48_1]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_48_2]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_48_3]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_48_4]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_48_5]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_48_6]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_48_7]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_48_8]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_48_9]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_48_10]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, shapeUG202_63_63_27_48_11]
  exact shapeUG202_63_63_27_48_12

end Koala7000.MiddleBanks
