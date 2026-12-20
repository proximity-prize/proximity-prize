import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats197_63_63_29 : triStatsFast 197 63 63 29 = (174825, 19880875, 7107770) := by decide +kernel

private theorem shapeRank145_197_63_63_29_0 : triRankChunk 145 63 63 29 70 128 0 = 552219 := by decide +kernel
private theorem shapeRank145_197_63_63_29_1 : triRankChunk 145 63 63 29 70 58 552219 = 4477490 := by decide +kernel
private theorem shapeRank145_197_63_63_29_2 : triRankChunk 145 63 63 29 58 0 4477490 = 7376750 := by decide +kernel
theorem shapeRank145_197_63_63_29 : triRankFastB 145 197 63 63 29 = 7376750 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 70 + 128 by decide, triRankChunk_add, Nat.zero_add, shapeRank145_197_63_63_29_0]
  rw [show 128 = 70 + 58 by decide, triRankChunk_add, Nat.zero_add, shapeRank145_197_63_63_29_1]
  exact shapeRank145_197_63_63_29_2

private def cML_shapeUG197_63_63_29_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_shapeUG197_63_63_29_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762, 796, 830, 865, 900, 936, 972, 1009, 1046]
private theorem cMF_shapeUG197_63_63_29_15 : cFastB 63 63 29 260 63 63 = 1050 := by decide +kernel
private theorem root_shapeUG197_63_63_29_15 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem cm_shapeUG197_63_63_29_15 : buildCMid 63 63 29 260 (nmin (197 + 1) 63) 0 = cML_shapeUG197_63_63_29_15 := by decide +kernel
private theorem rl_shapeUG197_63_63_29_15 : buildRInf 15 1050 200 1 = rIL_shapeUG197_63_63_29_15 := by decide +kernel
private theorem shapeUG197_63_63_29_15_0 : pluckerChunk 197 63 63 29 260 15 32 cML_shapeUG197_63_63_29_15 rIL_shapeUG197_63_63_29_15 1050 26 297 0 0 = (295435, 5267660) := by decide +kernel
private theorem shapeUG197_63_63_29_15_1 : pluckerChunk 197 63 63 29 260 15 32 cML_shapeUG197_63_63_29_15 rIL_shapeUG197_63_63_29_15 1050 26 271 295435 5267660 = (2027295, 40625898) := by decide +kernel
private theorem shapeUG197_63_63_29_15_2 : pluckerChunk 197 63 63 29 260 15 32 cML_shapeUG197_63_63_29_15 rIL_shapeUG197_63_63_29_15 1050 26 245 2027295 40625898 = (5608931, 134998041) := by decide +kernel
private theorem shapeUG197_63_63_29_15_3 : pluckerChunk 197 63 63 29 260 15 32 cML_shapeUG197_63_63_29_15 rIL_shapeUG197_63_63_29_15 1050 26 219 5608931 134998041 = (8839484, 289904161) := by decide +kernel
private theorem shapeUG197_63_63_29_15_4 : pluckerChunk 197 63 63 29 260 15 32 cML_shapeUG197_63_63_29_15 rIL_shapeUG197_63_63_29_15 1050 26 193 8839484 289904161 = (11361536, 476095140) := by decide +kernel
private theorem shapeUG197_63_63_29_15_5 : pluckerChunk 197 63 63 29 260 15 32 cML_shapeUG197_63_63_29_15 rIL_shapeUG197_63_63_29_15 1050 26 167 11361536 476095140 = (13173788, 656796323) := by decide +kernel
private theorem shapeUG197_63_63_29_15_6 : pluckerChunk 197 63 63 29 260 15 32 cML_shapeUG197_63_63_29_15 rIL_shapeUG197_63_63_29_15 1050 26 141 13173788 656796323 = (14276240, 795098089) := by decide +kernel
private theorem shapeUG197_63_63_29_15_7 : pluckerChunk 197 63 63 29 260 15 32 cML_shapeUG197_63_63_29_15 rIL_shapeUG197_63_63_29_15 1050 26 115 14276240 795098089 = (14696958, 858479755) := by decide +kernel
private theorem shapeUG197_63_63_29_15_8 : pluckerChunk 197 63 63 29 260 15 32 cML_shapeUG197_63_63_29_15 rIL_shapeUG197_63_63_29_15 1050 26 89 14696958 858479755 = (14731779, 864554880) := by decide +kernel
private theorem shapeUG197_63_63_29_15_9 : pluckerChunk 197 63 63 29 260 15 32 cML_shapeUG197_63_63_29_15 rIL_shapeUG197_63_63_29_15 1050 26 63 14731779 864554880 = (14731779, 864554880) := by decide +kernel
private theorem shapeUG197_63_63_29_15_10 : pluckerChunk 197 63 63 29 260 15 32 cML_shapeUG197_63_63_29_15 rIL_shapeUG197_63_63_29_15 1050 26 37 14731779 864554880 = (14731779, 864554880) := by decide +kernel
private theorem shapeUG197_63_63_29_15_11 : pluckerChunk 197 63 63 29 260 15 32 cML_shapeUG197_63_63_29_15 rIL_shapeUG197_63_63_29_15 1050 26 11 14731779 864554880 = (14731779, 864554880) := by decide +kernel
private theorem shapeUG197_63_63_29_15_12 : pluckerChunk 197 63 63 29 260 15 32 cML_shapeUG197_63_63_29_15 rIL_shapeUG197_63_63_29_15 1050 11 0 14731779 864554880 = (14731779, 864554880) := by decide +kernel
theorem shapeUG197_63_63_29_15 : pluckerUGFast 197 63 63 29 260 15 = (14731779, 864554880) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG197_63_63_29_15 root_shapeUG197_63_63_29_15 cm_shapeUG197_63_63_29_15 rl_shapeUG197_63_63_29_15
  rw [show 63 + 260 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, shapeUG197_63_63_29_15_0]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, shapeUG197_63_63_29_15_1]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, shapeUG197_63_63_29_15_2]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, shapeUG197_63_63_29_15_3]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, shapeUG197_63_63_29_15_4]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, shapeUG197_63_63_29_15_5]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, shapeUG197_63_63_29_15_6]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, shapeUG197_63_63_29_15_7]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, shapeUG197_63_63_29_15_8]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, shapeUG197_63_63_29_15_9]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, shapeUG197_63_63_29_15_10]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, shapeUG197_63_63_29_15_11]
  exact shapeUG197_63_63_29_15_12

private def cML_shapeUG197_63_63_29_44 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_shapeUG197_63_63_29_44 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_shapeUG197_63_63_29_44 : cFastB 63 63 29 260 63 63 = 1050 := by decide +kernel
private theorem root_shapeUG197_63_63_29_44 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem cm_shapeUG197_63_63_29_44 : buildCMid 63 63 29 260 (nmin (197 + 1) 63) 0 = cML_shapeUG197_63_63_29_44 := by decide +kernel
private theorem rl_shapeUG197_63_63_29_44 : buildRInf 44 1050 200 1 = rIL_shapeUG197_63_63_29_44 := by decide +kernel
private theorem shapeUG197_63_63_29_44_0 : pluckerChunk 197 63 63 29 260 44 32 cML_shapeUG197_63_63_29_44 rIL_shapeUG197_63_63_29_44 1050 26 297 0 0 = (245294, 11487986) := by decide +kernel
private theorem shapeUG197_63_63_29_44_1 : pluckerChunk 197 63 63 29 260 44 32 cML_shapeUG197_63_63_29_44 rIL_shapeUG197_63_63_29_44 1050 26 271 245294 11487986 = (1657458, 81306663) := by decide +kernel
private theorem shapeUG197_63_63_29_44_2 : pluckerChunk 197 63 63 29 260 44 32 cML_shapeUG197_63_63_29_44 rIL_shapeUG197_63_63_29_44 1050 26 245 1657458 81306663 = (4484243, 240004294) := by decide +kernel
private theorem shapeUG197_63_63_29_44_3 : pluckerChunk 197 63 63 29 260 44 32 cML_shapeUG197_63_63_29_44 rIL_shapeUG197_63_63_29_44 1050 26 219 4484243 240004294 = (6857757, 428650843) := by decide +kernel
private theorem shapeUG197_63_63_29_44_4 : pluckerChunk 197 63 63 29 260 44 32 cML_shapeUG197_63_63_29_44 rIL_shapeUG197_63_63_29_44 1050 26 193 6857757 428650843 = (8521471, 604083620) := by decide +kernel
private theorem shapeUG197_63_63_29_44_5 : pluckerChunk 197 63 63 29 260 44 32 cML_shapeUG197_63_63_29_44 rIL_shapeUG197_63_63_29_44 1050 26 167 8521471 604083620 = (9475390, 729392463) := by decide +kernel
private theorem shapeUG197_63_63_29_44_6 : pluckerChunk 197 63 63 29 260 44 32 cML_shapeUG197_63_63_29_44 rIL_shapeUG197_63_63_29_44 1050 26 141 9475390 729392463 = (9763704, 774625441) := by decide +kernel
private theorem shapeUG197_63_63_29_44_7 : pluckerChunk 197 63 63 29 260 44 32 cML_shapeUG197_63_63_29_44 rIL_shapeUG197_63_63_29_44 1050 26 115 9763704 774625441 = (9768946, 775585493) := by decide +kernel
private theorem shapeUG197_63_63_29_44_8 : pluckerChunk 197 63 63 29 260 44 32 cML_shapeUG197_63_63_29_44 rIL_shapeUG197_63_63_29_44 1050 26 89 9768946 775585493 = (9768946, 775585493) := by decide +kernel
private theorem shapeUG197_63_63_29_44_9 : pluckerChunk 197 63 63 29 260 44 32 cML_shapeUG197_63_63_29_44 rIL_shapeUG197_63_63_29_44 1050 26 63 9768946 775585493 = (9768946, 775585493) := by decide +kernel
private theorem shapeUG197_63_63_29_44_10 : pluckerChunk 197 63 63 29 260 44 32 cML_shapeUG197_63_63_29_44 rIL_shapeUG197_63_63_29_44 1050 26 37 9768946 775585493 = (9768946, 775585493) := by decide +kernel
private theorem shapeUG197_63_63_29_44_11 : pluckerChunk 197 63 63 29 260 44 32 cML_shapeUG197_63_63_29_44 rIL_shapeUG197_63_63_29_44 1050 26 11 9768946 775585493 = (9768946, 775585493) := by decide +kernel
private theorem shapeUG197_63_63_29_44_12 : pluckerChunk 197 63 63 29 260 44 32 cML_shapeUG197_63_63_29_44 rIL_shapeUG197_63_63_29_44 1050 11 0 9768946 775585493 = (9768946, 775585493) := by decide +kernel
theorem shapeUG197_63_63_29_44 : pluckerUGFast 197 63 63 29 260 44 = (9768946, 775585493) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG197_63_63_29_44 root_shapeUG197_63_63_29_44 cm_shapeUG197_63_63_29_44 rl_shapeUG197_63_63_29_44
  rw [show 63 + 260 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, shapeUG197_63_63_29_44_0]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, shapeUG197_63_63_29_44_1]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, shapeUG197_63_63_29_44_2]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, shapeUG197_63_63_29_44_3]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, shapeUG197_63_63_29_44_4]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, shapeUG197_63_63_29_44_5]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, shapeUG197_63_63_29_44_6]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, shapeUG197_63_63_29_44_7]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, shapeUG197_63_63_29_44_8]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, shapeUG197_63_63_29_44_9]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, shapeUG197_63_63_29_44_10]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, shapeUG197_63_63_29_44_11]
  exact shapeUG197_63_63_29_44_12

end Koala7000.MiddleBanks
