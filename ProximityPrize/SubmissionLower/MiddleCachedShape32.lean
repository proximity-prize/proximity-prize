import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats205_61_61_23 : triStatsFast 205 61 61 23 = (164268, 19260852, 6332196) := by decide +kernel

private theorem shapeRank150_205_61_61_23_0 : triRankChunk 150 61 61 23 70 136 0 = 414243 := by decide +kernel
private theorem shapeRank150_205_61_61_23_1 : triRankChunk 150 61 61 23 70 66 414243 = 3730401 := by decide +kernel
private theorem shapeRank150_205_61_61_23_2 : triRankChunk 150 61 61 23 66 0 3730401 = 7209669 := by decide +kernel
theorem shapeRank150_205_61_61_23 : triRankFastB 150 205 61 61 23 = 7209669 := by
  apply triRankFastB_of_chunk
  rw [show 205 + 1 = 70 + 136 by decide, triRankChunk_add, Nat.zero_add, shapeRank150_205_61_61_23_0]
  rw [show 136 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, shapeRank150_205_61_61_23_1]
  exact shapeRank150_205_61_61_23_2

private def cML_shapeUG205_61_61_23_23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 683, 705, 726, 746, 765, 783, 800, 816, 831, 845, 858, 870, 881, 891, 900, 908, 915, 921, 926, 930, 933, 935]
private def rIL_shapeUG205_61_61_23_23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853, 894]
private theorem cMF_shapeUG205_61_61_23_23 : cFastB 61 61 23 266 61 61 = 936 := by decide +kernel
private theorem root_shapeUG205_61_61_23_23 : Nat.sqrt 936 = 30 := by decide +kernel
private theorem cm_shapeUG205_61_61_23_23 : buildCMid 61 61 23 266 (nmin (205 + 1) 61) 0 = cML_shapeUG205_61_61_23_23 := by decide +kernel
private theorem rl_shapeUG205_61_61_23_23 : buildRInf 23 936 200 1 = rIL_shapeUG205_61_61_23_23 := by decide +kernel
private theorem shapeUG205_61_61_23_23_0 : pluckerChunk 205 61 61 23 266 23 30 cML_shapeUG205_61_61_23_23 rIL_shapeUG205_61_61_23_23 936 26 301 0 0 = (295435, 7631140) := by decide +kernel
private theorem shapeUG205_61_61_23_23_1 : pluckerChunk 205 61 61 23 266 23 30 cML_shapeUG205_61_61_23_23 rIL_shapeUG205_61_61_23_23 936 26 275 295435 7631140 = (2025148, 56809175) := by decide +kernel
private theorem shapeUG205_61_61_23_23_2 : pluckerChunk 205 61 61 23 266 23 30 cML_shapeUG205_61_61_23_23 rIL_shapeUG205_61_61_23_23 936 26 249 2025148 56809175 = (5277587, 175440447) := by decide +kernel
private theorem shapeUG205_61_61_23_23_3 : pluckerChunk 205 61 61 23 266 23 30 cML_shapeUG205_61_61_23_23 rIL_shapeUG205_61_61_23_23 936 26 223 5277587 175440447 = (8073757, 344722417) := by decide +kernel
private theorem shapeUG205_61_61_23_23_4 : pluckerChunk 205 61 61 23 266 23 30 cML_shapeUG205_61_61_23_23 rIL_shapeUG205_61_61_23_23 936 26 197 8073757 344722417 = (10237191, 531908923) := by decide +kernel
private theorem shapeUG205_61_61_23_23_5 : pluckerChunk 205 61 61 23 266 23 30 cML_shapeUG205_61_61_23_23 rIL_shapeUG205_61_61_23_23 936 26 171 10237191 531908923 = (11767889, 704097693) := by decide +kernel
private theorem shapeUG205_61_61_23_23_6 : pluckerChunk 205 61 61 23 266 23 30 cML_shapeUG205_61_61_23_23 rIL_shapeUG205_61_61_23_23 936 26 145 11767889 704097693 = (12665851, 828386203) := by decide +kernel
private theorem shapeUG205_61_61_23_23_7 : pluckerChunk 205 61 61 23 266 23 30 cML_shapeUG205_61_61_23_23 rIL_shapeUG205_61_61_23_23 936 26 119 12665851 828386203 = (12959637, 876560152) := by decide +kernel
private theorem shapeUG205_61_61_23_23_8 : pluckerChunk 205 61 61 23 266 23 30 cML_shapeUG205_61_61_23_23 rIL_shapeUG205_61_61_23_23 936 26 93 12959637 876560152 = (12968582, 878252557) := by decide +kernel
private theorem shapeUG205_61_61_23_23_9 : pluckerChunk 205 61 61 23 266 23 30 cML_shapeUG205_61_61_23_23 rIL_shapeUG205_61_61_23_23 936 26 67 12968582 878252557 = (12968582, 878252557) := by decide +kernel
private theorem shapeUG205_61_61_23_23_10 : pluckerChunk 205 61 61 23 266 23 30 cML_shapeUG205_61_61_23_23 rIL_shapeUG205_61_61_23_23 936 26 41 12968582 878252557 = (12968582, 878252557) := by decide +kernel
private theorem shapeUG205_61_61_23_23_11 : pluckerChunk 205 61 61 23 266 23 30 cML_shapeUG205_61_61_23_23 rIL_shapeUG205_61_61_23_23 936 26 15 12968582 878252557 = (12968582, 878252557) := by decide +kernel
private theorem shapeUG205_61_61_23_23_12 : pluckerChunk 205 61 61 23 266 23 30 cML_shapeUG205_61_61_23_23 rIL_shapeUG205_61_61_23_23 936 15 0 12968582 878252557 = (12968582, 878252557) := by decide +kernel
theorem shapeUG205_61_61_23_23 : pluckerUGFast 205 61 61 23 266 23 = (12968582, 878252557) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG205_61_61_23_23 root_shapeUG205_61_61_23_23 cm_shapeUG205_61_61_23_23 rl_shapeUG205_61_61_23_23
  rw [show 61 + 266 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_23_0]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_23_1]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_23_2]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_23_3]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_23_4]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_23_5]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_23_6]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_23_7]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_23_8]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_23_9]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_23_10]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_23_11]
  exact shapeUG205_61_61_23_23_12

private def cML_shapeUG205_61_61_23_35 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 683, 705, 726, 746, 765, 783, 800, 816, 831, 845, 858, 870, 881, 891, 900, 908, 915, 921, 926, 930, 933, 935]
private def rIL_shapeUG205_61_61_23_35 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_shapeUG205_61_61_23_35 : cFastB 61 61 23 266 61 61 = 936 := by decide +kernel
private theorem root_shapeUG205_61_61_23_35 : Nat.sqrt 936 = 30 := by decide +kernel
private theorem cm_shapeUG205_61_61_23_35 : buildCMid 61 61 23 266 (nmin (205 + 1) 61) 0 = cML_shapeUG205_61_61_23_35 := by decide +kernel
private theorem rl_shapeUG205_61_61_23_35 : buildRInf 35 936 200 1 = rIL_shapeUG205_61_61_23_35 := by decide +kernel
private theorem shapeUG205_61_61_23_35_0 : pluckerChunk 205 61 61 23 266 35 30 cML_shapeUG205_61_61_23_35 rIL_shapeUG205_61_61_23_35 936 26 301 0 0 = (274687, 10391800) := by decide +kernel
private theorem shapeUG205_61_61_23_35_1 : pluckerChunk 205 61 61 23 266 35 30 cML_shapeUG205_61_61_23_35 rIL_shapeUG205_61_61_23_35 936 26 275 274687 10391800 = (1872268, 74998487) := by decide +kernel
private theorem shapeUG205_61_61_23_35_2 : pluckerChunk 205 61 61 23 266 35 30 cML_shapeUG205_61_61_23_35 rIL_shapeUG205_61_61_23_35 936 26 249 1872268 74998487 = (4841247, 219495787) := by decide +kernel
private theorem shapeUG205_61_61_23_35_3 : pluckerChunk 205 61 61 23 266 35 30 cML_shapeUG205_61_61_23_35 rIL_shapeUG205_61_61_23_35 936 26 223 4841247 219495787 = (7336857, 401461987) := by decide +kernel
private theorem shapeUG205_61_61_23_35_4 : pluckerChunk 205 61 61 23 266 35 30 cML_shapeUG205_61_61_23_35 rIL_shapeUG205_61_61_23_35 936 26 197 7336857 401461987 = (9199731, 585703603) := by decide +kernel
private theorem shapeUG205_61_61_23_35_5 : pluckerChunk 205 61 61 23 266 35 30 cML_shapeUG205_61_61_23_35 rIL_shapeUG205_61_61_23_35 936 26 171 9199731 585703603 = (10429869, 739318363) := by decide +kernel
private theorem shapeUG205_61_61_23_35_6 : pluckerChunk 205 61 61 23 266 35 30 cML_shapeUG205_61_61_23_35 rIL_shapeUG205_61_61_23_35 936 26 145 10429869 739318363 = (11028567, 829588981) := by decide +kernel
private theorem shapeUG205_61_61_23_35_7 : pluckerChunk 205 61 61 23 266 35 30 cML_shapeUG205_61_61_23_35 rIL_shapeUG205_61_61_23_35 936 26 119 11028567 829588981 = (11122095, 846008706) := by decide +kernel
private theorem shapeUG205_61_61_23_35_8 : pluckerChunk 205 61 61 23 266 35 30 cML_shapeUG205_61_61_23_35 rIL_shapeUG205_61_61_23_35 936 26 93 11122095 846008706 = (11122095, 846008706) := by decide +kernel
private theorem shapeUG205_61_61_23_35_9 : pluckerChunk 205 61 61 23 266 35 30 cML_shapeUG205_61_61_23_35 rIL_shapeUG205_61_61_23_35 936 26 67 11122095 846008706 = (11122095, 846008706) := by decide +kernel
private theorem shapeUG205_61_61_23_35_10 : pluckerChunk 205 61 61 23 266 35 30 cML_shapeUG205_61_61_23_35 rIL_shapeUG205_61_61_23_35 936 26 41 11122095 846008706 = (11122095, 846008706) := by decide +kernel
private theorem shapeUG205_61_61_23_35_11 : pluckerChunk 205 61 61 23 266 35 30 cML_shapeUG205_61_61_23_35 rIL_shapeUG205_61_61_23_35 936 26 15 11122095 846008706 = (11122095, 846008706) := by decide +kernel
private theorem shapeUG205_61_61_23_35_12 : pluckerChunk 205 61 61 23 266 35 30 cML_shapeUG205_61_61_23_35 rIL_shapeUG205_61_61_23_35 936 15 0 11122095 846008706 = (11122095, 846008706) := by decide +kernel
theorem shapeUG205_61_61_23_35 : pluckerUGFast 205 61 61 23 266 35 = (11122095, 846008706) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG205_61_61_23_35 root_shapeUG205_61_61_23_35 cm_shapeUG205_61_61_23_35 rl_shapeUG205_61_61_23_35
  rw [show 61 + 266 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_35_0]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_35_1]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_35_2]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_35_3]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_35_4]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_35_5]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_35_6]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_35_7]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_35_8]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_35_9]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_35_10]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_35_11]
  exact shapeUG205_61_61_23_35_12

private def cML_shapeUG205_61_61_23_37 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 683, 705, 726, 746, 765, 783, 800, 816, 831, 845, 858, 870, 881, 891, 900, 908, 915, 921, 926, 930, 933, 935]
private def rIL_shapeUG205_61_61_23_37 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_shapeUG205_61_61_23_37 : cFastB 61 61 23 266 61 61 = 936 := by decide +kernel
private theorem root_shapeUG205_61_61_23_37 : Nat.sqrt 936 = 30 := by decide +kernel
private theorem cm_shapeUG205_61_61_23_37 : buildCMid 61 61 23 266 (nmin (205 + 1) 61) 0 = cML_shapeUG205_61_61_23_37 := by decide +kernel
private theorem rl_shapeUG205_61_61_23_37 : buildRInf 37 936 200 1 = rIL_shapeUG205_61_61_23_37 := by decide +kernel
private theorem shapeUG205_61_61_23_37_0 : pluckerChunk 205 61 61 23 266 37 30 cML_shapeUG205_61_61_23_37 rIL_shapeUG205_61_61_23_37 936 26 301 0 0 = (271229, 10803498) := by decide +kernel
private theorem shapeUG205_61_61_23_37_1 : pluckerChunk 205 61 61 23 266 37 30 cML_shapeUG205_61_61_23_37 rIL_shapeUG205_61_61_23_37 936 26 275 271229 10803498 = (1846788, 77673319) := by decide +kernel
private theorem shapeUG205_61_61_23_37_2 : pluckerChunk 205 61 61 23 266 37 30 cML_shapeUG205_61_61_23_37 rIL_shapeUG205_61_61_23_37 936 26 249 1846788 77673319 = (4769255, 225755375) := by decide +kernel
private theorem shapeUG205_61_61_23_37_3 : pluckerChunk 205 61 61 23 266 37 30 cML_shapeUG205_61_61_23_37 rIL_shapeUG205_61_61_23_37 936 26 223 4769255 225755375 = (7216193, 409064735) := by decide +kernel
private theorem shapeUG205_61_61_23_37_4 : pluckerChunk 205 61 61 23 266 37 30 cML_shapeUG205_61_61_23_37 rIL_shapeUG205_61_61_23_37 936 26 197 7216193 409064735 = (9030395, 592118567) := by decide +kernel
private theorem shapeUG205_61_61_23_37_5 : pluckerChunk 205 61 61 23 266 37 30 cML_shapeUG205_61_61_23_37 rIL_shapeUG205_61_61_23_37 936 26 171 9030395 592118567 = (10211861, 742014599) := by decide +kernel
private theorem shapeUG205_61_61_23_37_6 : pluckerChunk 205 61 61 23 266 37 30 cML_shapeUG205_61_61_23_37 rIL_shapeUG205_61_61_23_37 936 26 145 10211861 742014599 = (10762992, 826204217) := by decide +kernel
private theorem shapeUG205_61_61_23_37_7 : pluckerChunk 205 61 61 23 266 37 30 cML_shapeUG205_61_61_23_37 rIL_shapeUG205_61_61_23_37 936 26 119 10762992 826204217 = (10835669, 839100478) := by decide +kernel
private theorem shapeUG205_61_61_23_37_8 : pluckerChunk 205 61 61 23 266 37 30 cML_shapeUG205_61_61_23_37 rIL_shapeUG205_61_61_23_37 936 26 93 10835669 839100478 = (10835669, 839100478) := by decide +kernel
private theorem shapeUG205_61_61_23_37_9 : pluckerChunk 205 61 61 23 266 37 30 cML_shapeUG205_61_61_23_37 rIL_shapeUG205_61_61_23_37 936 26 67 10835669 839100478 = (10835669, 839100478) := by decide +kernel
private theorem shapeUG205_61_61_23_37_10 : pluckerChunk 205 61 61 23 266 37 30 cML_shapeUG205_61_61_23_37 rIL_shapeUG205_61_61_23_37 936 26 41 10835669 839100478 = (10835669, 839100478) := by decide +kernel
private theorem shapeUG205_61_61_23_37_11 : pluckerChunk 205 61 61 23 266 37 30 cML_shapeUG205_61_61_23_37 rIL_shapeUG205_61_61_23_37 936 26 15 10835669 839100478 = (10835669, 839100478) := by decide +kernel
private theorem shapeUG205_61_61_23_37_12 : pluckerChunk 205 61 61 23 266 37 30 cML_shapeUG205_61_61_23_37 rIL_shapeUG205_61_61_23_37 936 15 0 10835669 839100478 = (10835669, 839100478) := by decide +kernel
theorem shapeUG205_61_61_23_37 : pluckerUGFast 205 61 61 23 266 37 = (10835669, 839100478) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG205_61_61_23_37 root_shapeUG205_61_61_23_37 cm_shapeUG205_61_61_23_37 rl_shapeUG205_61_61_23_37
  rw [show 61 + 266 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_37_0]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_37_1]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_37_2]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_37_3]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_37_4]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_37_5]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_37_6]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_37_7]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_37_8]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_37_9]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_37_10]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, shapeUG205_61_61_23_37_11]
  exact shapeUG205_61_61_23_37_12

end Koala7000.MiddleBanks
