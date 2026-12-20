import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part27
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats195_60_60_26 : triStatsFast 195 60 60 26 = (156870, 17571015, 6047874) := by decide +kernel

private theorem projectionRank143_195_60_60_26_0 : triRankChunk 143 60 60 26 70 126 0 = 469029 := by decide +kernel
private theorem projectionRank143_195_60_60_26_1 : triRankChunk 143 60 60 26 70 56 469029 = 3993504 := by decide +kernel
private theorem projectionRank143_195_60_60_26_2 : triRankChunk 143 60 60 26 56 0 3993504 = 6541374 := by decide +kernel
theorem projectionRank143_195_60_60_26 : triRankFastB 143 195 60 60 26 = 6541374 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 70 + 126 by decide, triRankChunk_add, Nat.zero_add, projectionRank143_195_60_60_26_0]
  rw [show 126 = 70 + 56 by decide, triRankChunk_add, Nat.zero_add, projectionRank143_195_60_60_26_1]
  exact projectionRank143_195_60_60_26_2
private def cML_projectionUG195_60_60_26_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 620, 645, 669, 692, 714, 735, 755, 774, 792, 809, 825, 840, 854, 867, 879, 890, 900, 909, 917, 924, 930, 935, 939, 942, 944]
private def rIL_projectionUG195_60_60_26_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916]
private theorem cMF_projectionUG195_60_60_26_5 : cFastB 60 60 26 255 60 60 = 945 := by decide +kernel
private theorem root_projectionUG195_60_60_26_5 : Nat.sqrt 945 = 30 := by decide +kernel
private theorem cm_projectionUG195_60_60_26_5 : buildCMid 60 60 26 255 (nmin (195 + 1) 60) 0 = cML_projectionUG195_60_60_26_5 := by decide +kernel
private theorem rl_projectionUG195_60_60_26_5 : buildRInf 5 945 200 1 = rIL_projectionUG195_60_60_26_5 := by decide +kernel
private theorem projectionUG195_60_60_26_5_0 : pluckerChunk 195 60 60 26 255 5 30 cML_projectionUG195_60_60_26_5 rIL_projectionUG195_60_60_26_5 945 26 289 0 0 = (309267, 2421390) := by decide +kernel
private theorem projectionUG195_60_60_26_5_1 : pluckerChunk 195 60 60 26 255 5 30 cML_projectionUG195_60_60_26_5 rIL_projectionUG195_60_60_26_5 945 26 263 309267 2421390 = (2129319, 21370092) := by decide +kernel
private theorem projectionUG195_60_60_26_5_2 : pluckerChunk 195 60 60 26 255 5 30 cML_projectionUG195_60_60_26_5 rIL_projectionUG195_60_60_26_5 945 26 237 2129319 21370092 = (5680389, 78996124) := by decide +kernel
private theorem projectionUG195_60_60_26_5_3 : pluckerChunk 195 60 60 26 255 5 30 cML_projectionUG195_60_60_26_5 rIL_projectionUG195_60_60_26_5 945 26 211 5680389 78996124 = (8894035, 191030420) := by decide +kernel
private theorem projectionUG195_60_60_26_5_4 : pluckerChunk 195 60 60 26 255 5 30 cML_projectionUG195_60_60_26_5 rIL_projectionUG195_60_60_26_5 945 26 185 8894035 191030420 = (11486663, 346284868) := by decide +kernel
private theorem projectionUG195_60_60_26_5_5 : pluckerChunk 195 60 60 26 255 5 30 cML_projectionUG195_60_60_26_5 rIL_projectionUG195_60_60_26_5 945 26 159 11486663 346284868 = (13440472, 513702495) := by decide +kernel
private theorem projectionUG195_60_60_26_5_6 : pluckerChunk 195 60 60 26 255 5 30 cML_projectionUG195_60_60_26_5 rIL_projectionUG195_60_60_26_5 945 26 133 13440472 513702495 = (14755461, 660064750) := by decide +kernel
private theorem projectionUG195_60_60_26_5_7 : pluckerChunk 195 60 60 26 255 5 30 cML_projectionUG195_60_60_26_5 rIL_projectionUG195_60_60_26_5 945 26 107 14755461 660064750 = (15437190, 752983985) := by decide +kernel
private theorem projectionUG195_60_60_26_5_8 : pluckerChunk 195 60 60 26 255 5 30 cML_projectionUG195_60_60_26_5 rIL_projectionUG195_60_60_26_5 945 26 81 15437190 752983985 = (15611845, 780955336) := by decide +kernel
private theorem projectionUG195_60_60_26_5_9 : pluckerChunk 195 60 60 26 255 5 30 cML_projectionUG195_60_60_26_5 rIL_projectionUG195_60_60_26_5 945 26 55 15611845 780955336 = (15614347, 781415743) := by decide +kernel
private theorem projectionUG195_60_60_26_5_10 : pluckerChunk 195 60 60 26 255 5 30 cML_projectionUG195_60_60_26_5 rIL_projectionUG195_60_60_26_5 945 26 29 15614347 781415743 = (15614347, 781415743) := by decide +kernel
private theorem projectionUG195_60_60_26_5_11 : pluckerChunk 195 60 60 26 255 5 30 cML_projectionUG195_60_60_26_5 rIL_projectionUG195_60_60_26_5 945 26 3 15614347 781415743 = (15614347, 781415743) := by decide +kernel
private theorem projectionUG195_60_60_26_5_12 : pluckerChunk 195 60 60 26 255 5 30 cML_projectionUG195_60_60_26_5 rIL_projectionUG195_60_60_26_5 945 3 0 15614347 781415743 = (15614347, 781415743) := by decide +kernel
theorem projectionUG195_60_60_26_5 : pluckerUGFast 195 60 60 26 255 5 = (15614347, 781415743) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG195_60_60_26_5 root_projectionUG195_60_60_26_5 cm_projectionUG195_60_60_26_5 rl_projectionUG195_60_60_26_5
  rw [show 60 + 255 = 26 + 289 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_5_0]
  rw [show 289 = 26 + 263 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_5_1]
  rw [show 263 = 26 + 237 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_5_2]
  rw [show 237 = 26 + 211 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_5_3]
  rw [show 211 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_5_4]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_5_5]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_5_6]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_5_7]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_5_8]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_5_9]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_5_10]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_5_11]
  exact projectionUG195_60_60_26_5_12
private def cML_projectionUG195_60_60_26_52 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 620, 645, 669, 692, 714, 735, 755, 774, 792, 809, 825, 840, 854, 867, 879, 890, 900, 909, 917, 924, 930, 935, 939, 942, 944]
private def rIL_projectionUG195_60_60_26_52 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_projectionUG195_60_60_26_52 : cFastB 60 60 26 255 60 60 = 945 := by decide +kernel
private theorem root_projectionUG195_60_60_26_52 : Nat.sqrt 945 = 30 := by decide +kernel
private theorem cm_projectionUG195_60_60_26_52 : buildCMid 60 60 26 255 (nmin (195 + 1) 60) 0 = cML_projectionUG195_60_60_26_52 := by decide +kernel
private theorem rl_projectionUG195_60_60_26_52 : buildRInf 52 945 200 1 = rIL_projectionUG195_60_60_26_52 := by decide +kernel
private theorem projectionUG195_60_60_26_52_0 : pluckerChunk 195 60 60 26 255 52 30 cML_projectionUG195_60_60_26_52 rIL_projectionUG195_60_60_26_52 945 26 289 0 0 = (228004, 12502608) := by decide +kernel
private theorem projectionUG195_60_60_26_52_1 : pluckerChunk 195 60 60 26 255 52 30 cML_projectionUG195_60_60_26_52 rIL_projectionUG195_60_60_26_52 945 26 263 228004 12502608 = (1529928, 87300987) := by decide +kernel
private theorem projectionUG195_60_60_26_52_2 : pluckerChunk 195 60 60 26 255 52 30 cML_projectionUG195_60_60_26_52 rIL_projectionUG195_60_60_26_52 945 26 237 1529928 87300987 = (3910777, 243797838) := by decide +kernel
private theorem projectionUG195_60_60_26_52_3 : pluckerChunk 195 60 60 26 255 52 30 cML_projectionUG195_60_60_26_52 rIL_projectionUG195_60_60_26_52 945 26 211 3910777 243797838 = (5769790, 411489843) := by decide +kernel
private theorem projectionUG195_60_60_26_52_4 : pluckerChunk 195 60 60 26 255 52 30 cML_projectionUG195_60_60_26_52 rIL_projectionUG195_60_60_26_52 945 26 185 5769790 411489843 = (6989983, 553197084) := by decide +kernel
private theorem projectionUG195_60_60_26_52_5 : pluckerChunk 195 60 60 26 255 52 30 cML_projectionUG195_60_60_26_52 rIL_projectionUG195_60_60_26_52 945 26 159 6989983 553197084 = (7573141, 635947744) := by decide +kernel
private theorem projectionUG195_60_60_26_52_6 : pluckerChunk 195 60 60 26 255 52 30 cML_projectionUG195_60_60_26_52 rIL_projectionUG195_60_60_26_52 945 26 133 7573141 635947744 = (7658116, 650083474) := by decide +kernel
private theorem projectionUG195_60_60_26_52_7 : pluckerChunk 195 60 60 26 255 52 30 cML_projectionUG195_60_60_26_52 rIL_projectionUG195_60_60_26_52 945 26 107 7658116 650083474 = (7658116, 650083474) := by decide +kernel
private theorem projectionUG195_60_60_26_52_8 : pluckerChunk 195 60 60 26 255 52 30 cML_projectionUG195_60_60_26_52 rIL_projectionUG195_60_60_26_52 945 26 81 7658116 650083474 = (7658116, 650083474) := by decide +kernel
private theorem projectionUG195_60_60_26_52_9 : pluckerChunk 195 60 60 26 255 52 30 cML_projectionUG195_60_60_26_52 rIL_projectionUG195_60_60_26_52 945 26 55 7658116 650083474 = (7658116, 650083474) := by decide +kernel
private theorem projectionUG195_60_60_26_52_10 : pluckerChunk 195 60 60 26 255 52 30 cML_projectionUG195_60_60_26_52 rIL_projectionUG195_60_60_26_52 945 26 29 7658116 650083474 = (7658116, 650083474) := by decide +kernel
private theorem projectionUG195_60_60_26_52_11 : pluckerChunk 195 60 60 26 255 52 30 cML_projectionUG195_60_60_26_52 rIL_projectionUG195_60_60_26_52 945 26 3 7658116 650083474 = (7658116, 650083474) := by decide +kernel
private theorem projectionUG195_60_60_26_52_12 : pluckerChunk 195 60 60 26 255 52 30 cML_projectionUG195_60_60_26_52 rIL_projectionUG195_60_60_26_52 945 3 0 7658116 650083474 = (7658116, 650083474) := by decide +kernel
theorem projectionUG195_60_60_26_52 : pluckerUGFast 195 60 60 26 255 52 = (7658116, 650083474) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG195_60_60_26_52 root_projectionUG195_60_60_26_52 cm_projectionUG195_60_60_26_52 rl_projectionUG195_60_60_26_52
  rw [show 60 + 255 = 26 + 289 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_52_0]
  rw [show 289 = 26 + 263 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_52_1]
  rw [show 263 = 26 + 237 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_52_2]
  rw [show 237 = 26 + 211 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_52_3]
  rw [show 211 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_52_4]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_52_5]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_52_6]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_52_7]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_52_8]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_52_9]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_52_10]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_52_11]
  exact projectionUG195_60_60_26_52_12
private def cML_projectionUG195_60_60_26_54 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 620, 645, 669, 692, 714, 735, 755, 774, 792, 809, 825, 840, 854, 867, 879, 890, 900, 909, 917, 924, 930, 935, 939, 942, 944]
private def rIL_projectionUG195_60_60_26_54 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_projectionUG195_60_60_26_54 : cFastB 60 60 26 255 60 60 = 945 := by decide +kernel
private theorem root_projectionUG195_60_60_26_54 : Nat.sqrt 945 = 30 := by decide +kernel
private theorem cm_projectionUG195_60_60_26_54 : buildCMid 60 60 26 255 (nmin (195 + 1) 60) 0 = cML_projectionUG195_60_60_26_54 := by decide +kernel
private theorem rl_projectionUG195_60_60_26_54 : buildRInf 54 945 200 1 = rIL_projectionUG195_60_60_26_54 := by decide +kernel
private theorem projectionUG195_60_60_26_54_0 : pluckerChunk 195 60 60 26 255 54 30 cML_projectionUG195_60_60_26_54 rIL_projectionUG195_60_60_26_54 945 26 289 0 0 = (224546, 12762154) := by decide +kernel
private theorem projectionUG195_60_60_26_54_1 : pluckerChunk 195 60 60 26 255 54 30 cML_projectionUG195_60_60_26_54 rIL_projectionUG195_60_60_26_54 945 26 263 224546 12762154 = (1504422, 88856763) := by decide +kernel
private theorem projectionUG195_60_60_26_54_2 : pluckerChunk 195 60 60 26 255 54 30 cML_projectionUG195_60_60_26_54 rIL_projectionUG195_60_60_26_54 945 26 237 1504422 88856763 = (3838075, 246919570) := by decide +kernel
private theorem projectionUG195_60_60_26_54_3 : pluckerChunk 195 60 60 26 255 54 30 cML_projectionUG195_60_60_26_54 rIL_projectionUG195_60_60_26_54 945 26 211 3838075 246919570 = (5647948, 413792107) := by decide +kernel
private theorem projectionUG195_60_60_26_54_4 : pluckerChunk 195 60 60 26 255 54 30 cML_projectionUG195_60_60_26_54 rIL_projectionUG195_60_60_26_54 945 26 185 5647948 413792107 = (6819001, 552124600) := by decide +kernel
private theorem projectionUG195_60_60_26_54_5 : pluckerChunk 195 60 60 26 255 54 30 cML_projectionUG195_60_60_26_54 rIL_projectionUG195_60_60_26_54 945 26 159 6819001 552124600 = (7354398, 629147289) := by decide +kernel
private theorem projectionUG195_60_60_26_54_6 : pluckerChunk 195 60 60 26 255 54 30 cML_projectionUG195_60_60_26_54 rIL_projectionUG195_60_60_26_54 945 26 133 7354398 629147289 = (7419733, 640139285) := by decide +kernel
private theorem projectionUG195_60_60_26_54_7 : pluckerChunk 195 60 60 26 255 54 30 cML_projectionUG195_60_60_26_54 rIL_projectionUG195_60_60_26_54 945 26 107 7419733 640139285 = (7419733, 640139285) := by decide +kernel
private theorem projectionUG195_60_60_26_54_8 : pluckerChunk 195 60 60 26 255 54 30 cML_projectionUG195_60_60_26_54 rIL_projectionUG195_60_60_26_54 945 26 81 7419733 640139285 = (7419733, 640139285) := by decide +kernel
private theorem projectionUG195_60_60_26_54_9 : pluckerChunk 195 60 60 26 255 54 30 cML_projectionUG195_60_60_26_54 rIL_projectionUG195_60_60_26_54 945 26 55 7419733 640139285 = (7419733, 640139285) := by decide +kernel
private theorem projectionUG195_60_60_26_54_10 : pluckerChunk 195 60 60 26 255 54 30 cML_projectionUG195_60_60_26_54 rIL_projectionUG195_60_60_26_54 945 26 29 7419733 640139285 = (7419733, 640139285) := by decide +kernel
private theorem projectionUG195_60_60_26_54_11 : pluckerChunk 195 60 60 26 255 54 30 cML_projectionUG195_60_60_26_54 rIL_projectionUG195_60_60_26_54 945 26 3 7419733 640139285 = (7419733, 640139285) := by decide +kernel
private theorem projectionUG195_60_60_26_54_12 : pluckerChunk 195 60 60 26 255 54 30 cML_projectionUG195_60_60_26_54 rIL_projectionUG195_60_60_26_54 945 3 0 7419733 640139285 = (7419733, 640139285) := by decide +kernel
theorem projectionUG195_60_60_26_54 : pluckerUGFast 195 60 60 26 255 54 = (7419733, 640139285) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG195_60_60_26_54 root_projectionUG195_60_60_26_54 cm_projectionUG195_60_60_26_54 rl_projectionUG195_60_60_26_54
  rw [show 60 + 255 = 26 + 289 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_54_0]
  rw [show 289 = 26 + 263 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_54_1]
  rw [show 263 = 26 + 237 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_54_2]
  rw [show 237 = 26 + 211 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_54_3]
  rw [show 211 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_54_4]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_54_5]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_54_6]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_54_7]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_54_8]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_54_9]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_54_10]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, projectionUG195_60_60_26_54_11]
  exact projectionUG195_60_60_26_54_12
theorem projectionStats197_59_59_24 : triStatsFast 197 59 59 24 = (151650, 17102400, 5711450) := by decide +kernel

private theorem projectionRank144_197_59_59_24_0 : triRankChunk 144 59 59 24 70 128 0 = 418511 := by decide +kernel
private theorem projectionRank144_197_59_59_24_1 : triRankChunk 144 59 59 24 70 58 418511 = 3715725 := by decide +kernel
private theorem projectionRank144_197_59_59_24_2 : triRankChunk 144 59 59 24 58 0 3715725 = 6372011 := by decide +kernel
theorem projectionRank144_197_59_59_24 : triRankFastB 144 197 59 59 24 = 6372011 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 70 + 128 by decide, triRankChunk_add, Nat.zero_add, projectionRank144_197_59_59_24_0]
  rw [show 128 = 70 + 58 by decide, triRankChunk_add, Nat.zero_add, projectionRank144_197_59_59_24_1]
  exact projectionRank144_197_59_59_24_2
private def cML_projectionUG197_59_59_24_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 550, 575, 600, 624, 647, 669, 690, 710, 729, 747, 764, 780, 795, 809, 822, 834, 845, 855, 864, 872, 879, 885, 890, 894, 897, 899]
private def rIL_projectionUG197_59_59_24_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882]
private theorem cMF_projectionUG197_59_59_24_3 : cFastB 59 59 24 256 59 59 = 900 := by decide +kernel
private theorem root_projectionUG197_59_59_24_3 : Nat.sqrt 900 = 30 := by decide +kernel
private theorem cm_projectionUG197_59_59_24_3 : buildCMid 59 59 24 256 (nmin (197 + 1) 59) 0 = cML_projectionUG197_59_59_24_3 := by decide +kernel
private theorem rl_projectionUG197_59_59_24_3 : buildRInf 3 900 200 1 = rIL_projectionUG197_59_59_24_3 := by decide +kernel
private theorem projectionUG197_59_59_24_3_0 : pluckerChunk 197 59 59 24 256 3 30 cML_projectionUG197_59_59_24_3 rIL_projectionUG197_59_59_24_3 900 26 289 0 0 = (316183, 1843064) := by decide +kernel
private theorem projectionUG197_59_59_24_3_1 : pluckerChunk 197 59 59 24 256 3 30 cML_projectionUG197_59_59_24_3 rIL_projectionUG197_59_59_24_3 900 26 263 316183 1843064 = (2179813, 17517867) := by decide +kernel
private theorem projectionUG197_59_59_24_3_2 : pluckerChunk 197 59 59 24 256 3 30 cML_projectionUG197_59_59_24_3 rIL_projectionUG197_59_59_24_3 900 26 237 2179813 17517867 = (5693373, 67806020) := by decide +kernel
private theorem projectionUG197_59_59_24_3_3 : pluckerChunk 197 59 59 24 256 3 30 cML_projectionUG197_59_59_24_3 rIL_projectionUG197_59_59_24_3 900 26 211 5693373 67806020 = (8877384, 170036781) := by decide +kernel
private theorem projectionUG197_59_59_24_3_4 : pluckerChunk 197 59 59 24 256 3 30 cML_projectionUG197_59_59_24_3 rIL_projectionUG197_59_59_24_3 900 26 185 8877384 170036781 = (11477063, 317672646) := by decide +kernel
private theorem projectionUG197_59_59_24_3_5 : pluckerChunk 197 59 59 24 256 3 30 cML_projectionUG197_59_59_24_3 rIL_projectionUG197_59_59_24_3 900 26 159 11477063 317672646 = (13468377, 482156472) := by decide +kernel
private theorem projectionUG197_59_59_24_3_6 : pluckerChunk 197 59 59 24 256 3 30 cML_projectionUG197_59_59_24_3 rIL_projectionUG197_59_59_24_3 900 26 133 13468377 482156472 = (14851291, 631854826) := by decide +kernel
private theorem projectionUG197_59_59_24_3_7 : pluckerChunk 197 59 59 24 256 3 30 cML_projectionUG197_59_59_24_3 rIL_projectionUG197_59_59_24_3 900 26 107 14851291 631854826 = (15627711, 735412204) := by decide +kernel
private theorem projectionUG197_59_59_24_3_8 : pluckerChunk 197 59 59 24 256 3 30 cML_projectionUG197_59_59_24_3 rIL_projectionUG197_59_59_24_3 900 26 81 15627711 735412204 = (15878104, 774842863) := by decide +kernel
private theorem projectionUG197_59_59_24_3_9 : pluckerChunk 197 59 59 24 256 3 30 cML_projectionUG197_59_59_24_3 rIL_projectionUG197_59_59_24_3 900 26 55 15878104 774842863 = (15890081, 777000731) := by decide +kernel
private theorem projectionUG197_59_59_24_3_10 : pluckerChunk 197 59 59 24 256 3 30 cML_projectionUG197_59_59_24_3 rIL_projectionUG197_59_59_24_3 900 26 29 15890081 777000731 = (15890081, 777000731) := by decide +kernel
private theorem projectionUG197_59_59_24_3_11 : pluckerChunk 197 59 59 24 256 3 30 cML_projectionUG197_59_59_24_3 rIL_projectionUG197_59_59_24_3 900 26 3 15890081 777000731 = (15890081, 777000731) := by decide +kernel
private theorem projectionUG197_59_59_24_3_12 : pluckerChunk 197 59 59 24 256 3 30 cML_projectionUG197_59_59_24_3 rIL_projectionUG197_59_59_24_3 900 3 0 15890081 777000731 = (15890081, 777000731) := by decide +kernel
theorem projectionUG197_59_59_24_3 : pluckerUGFast 197 59 59 24 256 3 = (15890081, 777000731) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG197_59_59_24_3 root_projectionUG197_59_59_24_3 cm_projectionUG197_59_59_24_3 rl_projectionUG197_59_59_24_3
  rw [show 59 + 256 = 26 + 289 by decide, pluckerChunk_add, Nat.zero_add, projectionUG197_59_59_24_3_0]
  rw [show 289 = 26 + 263 by decide, pluckerChunk_add, Nat.zero_add, projectionUG197_59_59_24_3_1]
  rw [show 263 = 26 + 237 by decide, pluckerChunk_add, Nat.zero_add, projectionUG197_59_59_24_3_2]
  rw [show 237 = 26 + 211 by decide, pluckerChunk_add, Nat.zero_add, projectionUG197_59_59_24_3_3]
  rw [show 211 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, projectionUG197_59_59_24_3_4]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, projectionUG197_59_59_24_3_5]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, projectionUG197_59_59_24_3_6]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, projectionUG197_59_59_24_3_7]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, projectionUG197_59_59_24_3_8]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, projectionUG197_59_59_24_3_9]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, projectionUG197_59_59_24_3_10]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, projectionUG197_59_59_24_3_11]
  exact projectionUG197_59_59_24_3_12
private def cML_projectionUG197_59_59_24_83 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 550, 575, 600, 624, 647, 669, 690, 710, 729, 747, 764, 780, 795, 809, 822, 834, 845, 855, 864, 872, 879, 885, 890, 894, 897, 899]
private def rIL_projectionUG197_59_59_24_83 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_projectionUG197_59_59_24_83 : cFastB 59 59 24 256 59 59 = 900 := by decide +kernel
private theorem root_projectionUG197_59_59_24_83 : Nat.sqrt 900 = 30 := by decide +kernel
private theorem cm_projectionUG197_59_59_24_83 : buildCMid 59 59 24 256 (nmin (197 + 1) 59) 0 = cML_projectionUG197_59_59_24_83 := by decide +kernel
private theorem rl_projectionUG197_59_59_24_83 : buildRInf 83 900 200 1 = rIL_projectionUG197_59_59_24_83 := by decide +kernel
private theorem projectionUG197_59_59_24_83_0 : pluckerChunk 197 59 59 24 256 83 30 cML_projectionUG197_59_59_24_83 rIL_projectionUG197_59_59_24_83 900 26 289 0 0 = (177863, 15267944) := by decide +kernel
private theorem projectionUG197_59_59_24_83_1 : pluckerChunk 197 59 59 24 256 83 30 cML_projectionUG197_59_59_24_83 rIL_projectionUG197_59_59_24_83 900 26 263 177863 15267944 = (1159799, 102172024) := by decide +kernel
private theorem projectionUG197_59_59_24_83_2 : pluckerChunk 197 59 59 24 256 83 30 cML_projectionUG197_59_59_24_83 rIL_projectionUG197_59_59_24_83 900 26 237 1159799 102172024 = (2782936, 260381485) := by decide +kernel
private theorem projectionUG197_59_59_24_83_3 : pluckerChunk 197 59 59 24 256 83 30 cML_projectionUG197_59_59_24_83 rIL_projectionUG197_59_59_24_83 900 26 211 2782936 260381485 = (3861468, 392175069) := by decide +kernel
private theorem projectionUG197_59_59_24_83_4 : pluckerChunk 197 59 59 24 256 83 30 cML_projectionUG197_59_59_24_83 rIL_projectionUG197_59_59_24_83 900 26 185 3861468 392175069 = (4335696, 462316820) := by decide +kernel
private theorem projectionUG197_59_59_24_83_5 : pluckerChunk 197 59 59 24 256 83 30 cML_projectionUG197_59_59_24_83 rIL_projectionUG197_59_59_24_83 900 26 159 4335696 462316820 = (4384197, 470670898) := by decide +kernel
private theorem projectionUG197_59_59_24_83_6 : pluckerChunk 197 59 59 24 256 83 30 cML_projectionUG197_59_59_24_83 rIL_projectionUG197_59_59_24_83 900 26 133 4384197 470670898 = (4384197, 470670898) := by decide +kernel
private theorem projectionUG197_59_59_24_83_7 : pluckerChunk 197 59 59 24 256 83 30 cML_projectionUG197_59_59_24_83 rIL_projectionUG197_59_59_24_83 900 26 107 4384197 470670898 = (4384197, 470670898) := by decide +kernel
private theorem projectionUG197_59_59_24_83_8 : pluckerChunk 197 59 59 24 256 83 30 cML_projectionUG197_59_59_24_83 rIL_projectionUG197_59_59_24_83 900 26 81 4384197 470670898 = (4384197, 470670898) := by decide +kernel
private theorem projectionUG197_59_59_24_83_9 : pluckerChunk 197 59 59 24 256 83 30 cML_projectionUG197_59_59_24_83 rIL_projectionUG197_59_59_24_83 900 26 55 4384197 470670898 = (4384197, 470670898) := by decide +kernel
private theorem projectionUG197_59_59_24_83_10 : pluckerChunk 197 59 59 24 256 83 30 cML_projectionUG197_59_59_24_83 rIL_projectionUG197_59_59_24_83 900 26 29 4384197 470670898 = (4384197, 470670898) := by decide +kernel
private theorem projectionUG197_59_59_24_83_11 : pluckerChunk 197 59 59 24 256 83 30 cML_projectionUG197_59_59_24_83 rIL_projectionUG197_59_59_24_83 900 26 3 4384197 470670898 = (4384197, 470670898) := by decide +kernel
private theorem projectionUG197_59_59_24_83_12 : pluckerChunk 197 59 59 24 256 83 30 cML_projectionUG197_59_59_24_83 rIL_projectionUG197_59_59_24_83 900 3 0 4384197 470670898 = (4384197, 470670898) := by decide +kernel
theorem projectionUG197_59_59_24_83 : pluckerUGFast 197 59 59 24 256 83 = (4384197, 470670898) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG197_59_59_24_83 root_projectionUG197_59_59_24_83 cm_projectionUG197_59_59_24_83 rl_projectionUG197_59_59_24_83
  rw [show 59 + 256 = 26 + 289 by decide, pluckerChunk_add, Nat.zero_add, projectionUG197_59_59_24_83_0]
  rw [show 289 = 26 + 263 by decide, pluckerChunk_add, Nat.zero_add, projectionUG197_59_59_24_83_1]
  rw [show 263 = 26 + 237 by decide, pluckerChunk_add, Nat.zero_add, projectionUG197_59_59_24_83_2]
  rw [show 237 = 26 + 211 by decide, pluckerChunk_add, Nat.zero_add, projectionUG197_59_59_24_83_3]
  rw [show 211 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, projectionUG197_59_59_24_83_4]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, projectionUG197_59_59_24_83_5]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, projectionUG197_59_59_24_83_6]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, projectionUG197_59_59_24_83_7]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, projectionUG197_59_59_24_83_8]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, projectionUG197_59_59_24_83_9]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, projectionUG197_59_59_24_83_10]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, projectionUG197_59_59_24_83_11]
  exact projectionUG197_59_59_24_83_12
theorem projectionStats199_62_62_27 : triStatsFast 199 62 62 27 = (170352, 19503204, 6788586) := by decide +kernel

private theorem projectionRank146_199_62_62_27_0 : triRankChunk 146 62 62 27 70 130 0 = 497406 := by decide +kernel
private theorem projectionRank146_199_62_62_27_1 : triRankChunk 146 62 62 27 70 60 497406 = 4199918 := by decide +kernel
private theorem projectionRank146_199_62_62_27_2 : triRankChunk 146 62 62 27 60 0 4199918 = 7239969 := by decide +kernel
theorem projectionRank146_199_62_62_27 : triRankFastB 146 199 62 62 27 = 7239969 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 70 + 130 by decide, triRankChunk_add, Nat.zero_add, projectionRank146_199_62_62_27_0]
  rw [show 130 = 70 + 60 by decide, triRankChunk_add, Nat.zero_add, projectionRank146_199_62_62_27_1]
  exact projectionRank146_199_62_62_27_2
private def cML_projectionUG199_62_62_27_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 657, 683, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005, 1007]
private def rIL_projectionUG199_62_62_27_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005]
private theorem cMF_projectionUG199_62_62_27_7 : cFastB 62 62 27 261 62 62 = 1008 := by decide +kernel
private theorem root_projectionUG199_62_62_27_7 : Nat.sqrt 1008 = 31 := by decide +kernel
private theorem cm_projectionUG199_62_62_27_7 : buildCMid 62 62 27 261 (nmin (199 + 1) 62) 0 = cML_projectionUG199_62_62_27_7 := by decide +kernel
private theorem rl_projectionUG199_62_62_27_7 : buildRInf 7 1008 200 1 = rIL_projectionUG199_62_62_27_7 := by decide +kernel
private theorem projectionUG199_62_62_27_7_0 : pluckerChunk 199 62 62 27 261 7 31 cML_projectionUG199_62_62_27_7 rIL_projectionUG199_62_62_27_7 1008 26 297 0 0 = (312725, 3073860) := by decide +kernel
private theorem projectionUG199_62_62_27_7_1 : pluckerChunk 199 62 62 27 261 7 31 cML_projectionUG199_62_62_27_7 rIL_projectionUG199_62_62_27_7 1008 26 271 312725 3073860 = (2154825, 25934028) := by decide +kernel
private theorem projectionUG199_62_62_27_7_2 : pluckerChunk 199 62 62 27 261 7 31 cML_projectionUG199_62_62_27_7 rIL_projectionUG199_62_62_27_7 1008 26 245 2154825 25934028 = (5907859, 93104894) := by decide +kernel
private theorem projectionUG199_62_62_27_7_3 : pluckerChunk 199 62 62 27 261 7 31 cML_projectionUG199_62_62_27_7 rIL_projectionUG199_62_62_27_7 1008 26 219 5907859 93104894 = (9368942, 219934348) := by decide +kernel
private theorem projectionUG199_62_62_27_7_4 : pluckerChunk 199 62 62 27 261 7 31 cML_projectionUG199_62_62_27_7 rIL_projectionUG199_62_62_27_7 1008 26 193 9368942 219934348 = (12165267, 392705217) := by decide +kernel
private theorem projectionUG199_62_62_27_7_5 : pluckerChunk 199 62 62 27 261 7 31 cML_projectionUG199_62_62_27_7 rIL_projectionUG199_62_62_27_7 1008 26 167 12165267 392705217 = (14280185, 578010389) := by decide +kernel
private theorem projectionUG199_62_62_27_7_6 : pluckerChunk 199 62 62 27 261 7 31 cML_projectionUG199_62_62_27_7 rIL_projectionUG199_62_62_27_7 1008 26 141 14280185 578010389 = (15713695, 740416737) := by decide +kernel
private theorem projectionUG199_62_62_27_7_7 : pluckerChunk 199 62 62 27 261 7 31 cML_projectionUG199_62_62_27_7 rIL_projectionUG199_62_62_27_7 1008 26 115 15713695 740416737 = (16469683, 845077035) := by decide +kernel
private theorem projectionUG199_62_62_27_7_8 : pluckerChunk 199 62 62 27 261 7 31 cML_projectionUG199_62_62_27_7 rIL_projectionUG199_62_62_27_7 1008 26 89 16469683 845077035 = (16672067, 877985447) := by decide +kernel
private theorem projectionUG199_62_62_27_7_9 : pluckerChunk 199 62 62 27 261 7 31 cML_projectionUG199_62_62_27_7 rIL_projectionUG199_62_62_27_7 1008 26 63 16672067 877985447 = (16676032, 878724874) := by decide +kernel
private theorem projectionUG199_62_62_27_7_10 : pluckerChunk 199 62 62 27 261 7 31 cML_projectionUG199_62_62_27_7 rIL_projectionUG199_62_62_27_7 1008 26 37 16676032 878724874 = (16676032, 878724874) := by decide +kernel
private theorem projectionUG199_62_62_27_7_11 : pluckerChunk 199 62 62 27 261 7 31 cML_projectionUG199_62_62_27_7 rIL_projectionUG199_62_62_27_7 1008 26 11 16676032 878724874 = (16676032, 878724874) := by decide +kernel
private theorem projectionUG199_62_62_27_7_12 : pluckerChunk 199 62 62 27 261 7 31 cML_projectionUG199_62_62_27_7 rIL_projectionUG199_62_62_27_7 1008 11 0 16676032 878724874 = (16676032, 878724874) := by decide +kernel
theorem projectionUG199_62_62_27_7 : pluckerUGFast 199 62 62 27 261 7 = (16676032, 878724874) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG199_62_62_27_7 root_projectionUG199_62_62_27_7 cm_projectionUG199_62_62_27_7 rl_projectionUG199_62_62_27_7
  rw [show 62 + 261 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, projectionUG199_62_62_27_7_0]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, projectionUG199_62_62_27_7_1]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, projectionUG199_62_62_27_7_2]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, projectionUG199_62_62_27_7_3]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, projectionUG199_62_62_27_7_4]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, projectionUG199_62_62_27_7_5]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, projectionUG199_62_62_27_7_6]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, projectionUG199_62_62_27_7_7]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, projectionUG199_62_62_27_7_8]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, projectionUG199_62_62_27_7_9]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, projectionUG199_62_62_27_7_10]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, projectionUG199_62_62_27_7_11]
  exact projectionUG199_62_62_27_7_12
private def cML_projectionUG199_62_62_27_30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 657, 683, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005, 1007]
private def rIL_projectionUG199_62_62_27_30 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 767, 814, 861, 909, 957, 1006]
private theorem cMF_projectionUG199_62_62_27_30 : cFastB 62 62 27 261 62 62 = 1008 := by decide +kernel
private theorem root_projectionUG199_62_62_27_30 : Nat.sqrt 1008 = 31 := by decide +kernel
private theorem cm_projectionUG199_62_62_27_30 : buildCMid 62 62 27 261 (nmin (199 + 1) 62) 0 = cML_projectionUG199_62_62_27_30 := by decide +kernel
private theorem rl_projectionUG199_62_62_27_30 : buildRInf 30 1008 200 1 = rIL_projectionUG199_62_62_27_30 := by decide +kernel
private theorem projectionUG199_62_62_27_30_0 : pluckerChunk 199 62 62 27 261 30 31 cML_projectionUG199_62_62_27_30 rIL_projectionUG199_62_62_27_30 1008 26 297 0 0 = (272958, 8961630) := by decide +kernel
private theorem projectionUG199_62_62_27_30_1 : pluckerChunk 199 62 62 27 261 30 31 cML_projectionUG199_62_62_27_30 rIL_projectionUG199_62_62_27_30 1008 26 271 272958 8961630 = (1861506, 65237739) := by decide +kernel
private theorem projectionUG199_62_62_27_30_2 : pluckerChunk 199 62 62 27 261 30 31 cML_projectionUG199_62_62_27_30 rIL_projectionUG199_62_62_27_30 1008 26 245 1861506 65237739 = (5002296, 199230929) := by decide +kernel
private theorem projectionUG199_62_62_27_30_3 : pluckerChunk 199 62 62 27 261 30 31 cML_projectionUG199_62_62_27_30 rIL_projectionUG199_62_62_27_30 1008 26 219 5002296 199230929 = (7687940, 377699167) := by decide +kernel
private theorem projectionUG199_62_62_27_30_4 : pluckerChunk 199 62 62 27 261 30 31 cML_projectionUG199_62_62_27_30 rIL_projectionUG199_62_62_27_30 1008 26 193 7687940 377699167 = (9692176, 562946333) := by decide +kernel
private theorem projectionUG199_62_62_27_30_5 : pluckerChunk 199 62 62 27 261 30 31 cML_projectionUG199_62_62_27_30 rIL_projectionUG199_62_62_27_30 1008 26 167 9692176 562946333 = (11015004, 719539211) := by decide +kernel
private theorem projectionUG199_62_62_27_30_6 : pluckerChunk 199 62 62 27 261 30 31 cML_projectionUG199_62_62_27_30 rIL_projectionUG199_62_62_27_30 1008 26 141 11015004 719539211 = (11658209, 812292897) := by decide +kernel
private theorem projectionUG199_62_62_27_30_7 : pluckerChunk 199 62 62 27 261 30 31 cML_projectionUG199_62_62_27_30 rIL_projectionUG199_62_62_27_30 1008 26 115 11658209 812292897 = (11760769, 829615519) := by decide +kernel
private theorem projectionUG199_62_62_27_30_8 : pluckerChunk 199 62 62 27 261 30 31 cML_projectionUG199_62_62_27_30 rIL_projectionUG199_62_62_27_30 1008 26 89 11760769 829615519 = (11760769, 829615519) := by decide +kernel
private theorem projectionUG199_62_62_27_30_9 : pluckerChunk 199 62 62 27 261 30 31 cML_projectionUG199_62_62_27_30 rIL_projectionUG199_62_62_27_30 1008 26 63 11760769 829615519 = (11760769, 829615519) := by decide +kernel
private theorem projectionUG199_62_62_27_30_10 : pluckerChunk 199 62 62 27 261 30 31 cML_projectionUG199_62_62_27_30 rIL_projectionUG199_62_62_27_30 1008 26 37 11760769 829615519 = (11760769, 829615519) := by decide +kernel
private theorem projectionUG199_62_62_27_30_11 : pluckerChunk 199 62 62 27 261 30 31 cML_projectionUG199_62_62_27_30 rIL_projectionUG199_62_62_27_30 1008 26 11 11760769 829615519 = (11760769, 829615519) := by decide +kernel
private theorem projectionUG199_62_62_27_30_12 : pluckerChunk 199 62 62 27 261 30 31 cML_projectionUG199_62_62_27_30 rIL_projectionUG199_62_62_27_30 1008 11 0 11760769 829615519 = (11760769, 829615519) := by decide +kernel
theorem projectionUG199_62_62_27_30 : pluckerUGFast 199 62 62 27 261 30 = (11760769, 829615519) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG199_62_62_27_30 root_projectionUG199_62_62_27_30 cm_projectionUG199_62_62_27_30 rl_projectionUG199_62_62_27_30
  rw [show 62 + 261 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, projectionUG199_62_62_27_30_0]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, projectionUG199_62_62_27_30_1]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, projectionUG199_62_62_27_30_2]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, projectionUG199_62_62_27_30_3]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, projectionUG199_62_62_27_30_4]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, projectionUG199_62_62_27_30_5]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, projectionUG199_62_62_27_30_6]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, projectionUG199_62_62_27_30_7]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, projectionUG199_62_62_27_30_8]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, projectionUG199_62_62_27_30_9]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, projectionUG199_62_62_27_30_10]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, projectionUG199_62_62_27_30_11]
  exact projectionUG199_62_62_27_30_12
theorem projectionStats205_61_61_26 : triStatsFast 205 61 61 26 = (170586, 20004570, 6681690) := by decide +kernel

private theorem projectionRank150_205_61_61_26_0 : triRankChunk 150 61 61 26 70 136 0 = 429021 := by decide +kernel
private theorem projectionRank150_205_61_61_26_1 : triRankChunk 150 61 61 26 70 66 429021 = 3871437 := by decide +kernel
private theorem projectionRank150_205_61_61_26_2 : triRankChunk 150 61 61 26 66 0 3871437 = 7481607 := by decide +kernel
theorem projectionRank150_205_61_61_26 : triRankFastB 150 205 61 61 26 = 7481607 := by
  apply triRankFastB_of_chunk
  rw [show 205 + 1 = 70 + 136 by decide, triRankChunk_add, Nat.zero_add, projectionRank150_205_61_61_26_0]
  rw [show 136 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, projectionRank150_205_61_61_26_1]
  exact projectionRank150_205_61_61_26_2
private def cML_projectionUG205_61_61_26_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 647, 672, 696, 719, 741, 762, 782, 801, 819, 836, 852, 867, 881, 894, 906, 917, 927, 936, 944, 951, 957, 962, 966, 969, 971]
private def rIL_projectionUG205_61_61_26_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952]
private theorem cMF_projectionUG205_61_61_26_2 : cFastB 61 61 26 266 61 61 = 972 := by decide +kernel
private theorem root_projectionUG205_61_61_26_2 : Nat.sqrt 972 = 31 := by decide +kernel
private theorem cm_projectionUG205_61_61_26_2 : buildCMid 61 61 26 266 (nmin (205 + 1) 61) 0 = cML_projectionUG205_61_61_26_2 := by decide +kernel
private theorem rl_projectionUG205_61_61_26_2 : buildRInf 2 972 200 1 = rIL_projectionUG205_61_61_26_2 := by decide +kernel
private theorem projectionUG205_61_61_26_2_0 : pluckerChunk 205 61 61 26 266 2 31 cML_projectionUG205_61_61_26_2 rIL_projectionUG205_61_61_26_2 972 26 301 0 0 = (331744, 1601788) := by decide +kernel
private theorem projectionUG205_61_61_26_2_1 : pluckerChunk 205 61 61 26 266 2 31 cML_projectionUG205_61_61_26_2 rIL_projectionUG205_61_61_26_2 972 26 275 331744 1601788 = (2295108, 16137627) := by decide +kernel
private theorem projectionUG205_61_61_26_2_2 : pluckerChunk 205 61 61 26 266 2 31 cML_projectionUG205_61_61_26_2 rIL_projectionUG205_61_61_26_2 972 26 249 2295108 16137627 = (6241733, 64868352) := by decide +kernel
private theorem projectionUG205_61_61_26_2_3 : pluckerChunk 205 61 61 26 266 2 31 cML_projectionUG205_61_61_26_2 rIL_projectionUG205_61_61_26_2 972 26 223 6241733 64868352 = (9961224, 169293130) := by decide +kernel
private theorem projectionUG205_61_61_26_2_4 : pluckerChunk 205 61 61 26 266 2 31 cML_projectionUG205_61_61_26_2 rIL_projectionUG205_61_61_26_2 972 26 197 9961224 169293130 = (13071916, 330453088) := by decide +kernel
private theorem projectionUG205_61_61_26_2_5 : pluckerChunk 205 61 61 26 266 2 31 cML_projectionUG205_61_61_26_2 rIL_projectionUG205_61_61_26_2 972 26 171 13071916 330453088 = (15526290, 520926072) := by decide +kernel
private theorem projectionUG205_61_61_26_2_6 : pluckerChunk 205 61 61 26 266 2 31 cML_projectionUG205_61_61_26_2 rIL_projectionUG205_61_61_26_2 972 26 145 15526290 520926072 = (17323592, 706626496) := by decide +kernel
private theorem projectionUG205_61_61_26_2_7 : pluckerChunk 205 61 61 26 266 2 31 cML_projectionUG205_61_61_26_2 rIL_projectionUG205_61_61_26_2 972 26 119 17323592 706626496 = (18463860, 853392050) := by decide +kernel
private theorem projectionUG205_61_61_26_2_8 : pluckerChunk 205 61 61 26 266 2 31 cML_projectionUG205_61_61_26_2 rIL_projectionUG205_61_61_26_2 972 26 93 18463860 853392050 = (18977295, 932079799) := by decide +kernel
private theorem projectionUG205_61_61_26_2_9 : pluckerChunk 205 61 61 26 266 2 31 cML_projectionUG205_61_61_26_2 rIL_projectionUG205_61_61_26_2 972 26 67 18977295 932079799 = (19065526, 947638634) := by decide +kernel
private theorem projectionUG205_61_61_26_2_10 : pluckerChunk 205 61 61 26 266 2 31 cML_projectionUG205_61_61_26_2 rIL_projectionUG205_61_61_26_2 972 26 41 19065526 947638634 = (19065526, 947638634) := by decide +kernel
private theorem projectionUG205_61_61_26_2_11 : pluckerChunk 205 61 61 26 266 2 31 cML_projectionUG205_61_61_26_2 rIL_projectionUG205_61_61_26_2 972 26 15 19065526 947638634 = (19065526, 947638634) := by decide +kernel
private theorem projectionUG205_61_61_26_2_12 : pluckerChunk 205 61 61 26 266 2 31 cML_projectionUG205_61_61_26_2 rIL_projectionUG205_61_61_26_2 972 15 0 19065526 947638634 = (19065526, 947638634) := by decide +kernel
theorem projectionUG205_61_61_26_2 : pluckerUGFast 205 61 61 26 266 2 = (19065526, 947638634) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG205_61_61_26_2 root_projectionUG205_61_61_26_2 cm_projectionUG205_61_61_26_2 rl_projectionUG205_61_61_26_2
  rw [show 61 + 266 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_2_0]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_2_1]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_2_2]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_2_3]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_2_4]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_2_5]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_2_6]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_2_7]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_2_8]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_2_9]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_2_10]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_2_11]
  exact projectionUG205_61_61_26_2_12
private def cML_projectionUG205_61_61_26_20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 647, 672, 696, 719, 741, 762, 782, 801, 819, 836, 852, 867, 881, 894, 906, 917, 927, 936, 944, 951, 957, 962, 966, 969, 971]
private def rIL_projectionUG205_61_61_26_20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814, 852, 891, 930, 970]
private theorem cMF_projectionUG205_61_61_26_20 : cFastB 61 61 26 266 61 61 = 972 := by decide +kernel
private theorem root_projectionUG205_61_61_26_20 : Nat.sqrt 972 = 31 := by decide +kernel
private theorem cm_projectionUG205_61_61_26_20 : buildCMid 61 61 26 266 (nmin (205 + 1) 61) 0 = cML_projectionUG205_61_61_26_20 := by decide +kernel
private theorem rl_projectionUG205_61_61_26_20 : buildRInf 20 972 200 1 = rIL_projectionUG205_61_61_26_20 := by decide +kernel
private theorem projectionUG205_61_61_26_20_0 : pluckerChunk 205 61 61 26 266 20 31 cML_projectionUG205_61_61_26_20 rIL_projectionUG205_61_61_26_20 972 26 301 0 0 = (300622, 6863170) := by decide +kernel
private theorem projectionUG205_61_61_26_20_1 : pluckerChunk 205 61 61 26 266 20 31 cML_projectionUG205_61_61_26_20 rIL_projectionUG205_61_61_26_20 972 26 275 300622 6863170 = (2065554, 51717687) := by decide +kernel
private theorem projectionUG205_61_61_26_20_2 : pluckerChunk 205 61 61 26 266 20 31 cML_projectionUG205_61_61_26_20 rIL_projectionUG205_61_61_26_20 972 26 249 2065554 51717687 = (5516772, 165038837) := by decide +kernel
private theorem projectionUG205_61_61_26_20_3 : pluckerChunk 205 61 61 26 266 20 31 cML_projectionUG205_61_61_26_20 rIL_projectionUG205_61_61_26_20 972 26 223 5516772 165038837 = (8519563, 334851802) := by decide +kernel
private theorem projectionUG205_61_61_26_20_4 : pluckerChunk 205 61 61 26 266 20 31 cML_projectionUG205_61_61_26_20 rIL_projectionUG205_61_61_26_20 972 26 197 8519563 334851802 = (10865283, 528409842) := by decide +kernel
private theorem projectionUG205_61_61_26_20_5 : pluckerChunk 205 61 61 26 266 20 31 cML_projectionUG205_61_61_26_20 rIL_projectionUG205_61_61_26_20 972 26 171 10865283 528409842 = (12553931, 711545314) := by decide +kernel
private theorem projectionUG205_61_61_26_20_6 : pluckerChunk 205 61 61 26 266 20 31 cML_projectionUG205_61_61_26_20 rIL_projectionUG205_61_61_26_20 972 26 145 12553931 711545314 = (13585507, 850090468) := by decide +kernel
private theorem projectionUG205_61_61_26_20_7 : pluckerChunk 205 61 61 26 266 20 31 cML_projectionUG205_61_61_26_20 rIL_projectionUG205_61_61_26_20 972 26 119 13585507 850090468 = (13977500, 912713530) := by decide +kernel
private theorem projectionUG205_61_61_26_20_8 : pluckerChunk 205 61 61 26 266 20 31 cML_projectionUG205_61_61_26_20 rIL_projectionUG205_61_61_26_20 972 26 93 13977500 912713530 = (14003628, 917522560) := by decide +kernel
private theorem projectionUG205_61_61_26_20_9 : pluckerChunk 205 61 61 26 266 20 31 cML_projectionUG205_61_61_26_20 rIL_projectionUG205_61_61_26_20 972 26 67 14003628 917522560 = (14003628, 917522560) := by decide +kernel
private theorem projectionUG205_61_61_26_20_10 : pluckerChunk 205 61 61 26 266 20 31 cML_projectionUG205_61_61_26_20 rIL_projectionUG205_61_61_26_20 972 26 41 14003628 917522560 = (14003628, 917522560) := by decide +kernel
private theorem projectionUG205_61_61_26_20_11 : pluckerChunk 205 61 61 26 266 20 31 cML_projectionUG205_61_61_26_20 rIL_projectionUG205_61_61_26_20 972 26 15 14003628 917522560 = (14003628, 917522560) := by decide +kernel
private theorem projectionUG205_61_61_26_20_12 : pluckerChunk 205 61 61 26 266 20 31 cML_projectionUG205_61_61_26_20 rIL_projectionUG205_61_61_26_20 972 15 0 14003628 917522560 = (14003628, 917522560) := by decide +kernel
theorem projectionUG205_61_61_26_20 : pluckerUGFast 205 61 61 26 266 20 = (14003628, 917522560) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG205_61_61_26_20 root_projectionUG205_61_61_26_20 cm_projectionUG205_61_61_26_20 rl_projectionUG205_61_61_26_20
  rw [show 61 + 266 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_20_0]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_20_1]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_20_2]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_20_3]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_20_4]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_20_5]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_20_6]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_20_7]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_20_8]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_20_9]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_20_10]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_20_11]
  exact projectionUG205_61_61_26_20_12
private def cML_projectionUG205_61_61_26_37 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 647, 672, 696, 719, 741, 762, 782, 801, 819, 836, 852, 867, 881, 894, 906, 917, 927, 936, 944, 951, 957, 962, 966, 969, 971]
private def rIL_projectionUG205_61_61_26_37 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_projectionUG205_61_61_26_37 : cFastB 61 61 26 266 61 61 = 972 := by decide +kernel
private theorem root_projectionUG205_61_61_26_37 : Nat.sqrt 972 = 31 := by decide +kernel
private theorem cm_projectionUG205_61_61_26_37 : buildCMid 61 61 26 266 (nmin (205 + 1) 61) 0 = cML_projectionUG205_61_61_26_37 := by decide +kernel
private theorem rl_projectionUG205_61_61_26_37 : buildRInf 37 972 200 1 = rIL_projectionUG205_61_61_26_37 := by decide +kernel
private theorem projectionUG205_61_61_26_37_0 : pluckerChunk 205 61 61 26 266 37 31 cML_projectionUG205_61_61_26_37 rIL_projectionUG205_61_61_26_37 972 26 301 0 0 = (271229, 10803498) := by decide +kernel
private theorem projectionUG205_61_61_26_37_1 : pluckerChunk 205 61 61 26 266 37 31 cML_projectionUG205_61_61_26_37 rIL_projectionUG205_61_61_26_37 972 26 275 271229 10803498 = (1848753, 77733042) := by decide +kernel
private theorem projectionUG205_61_61_26_37_2 : pluckerChunk 205 61 61 26 266 37 31 cML_projectionUG205_61_61_26_37 rIL_projectionUG205_61_61_26_37 972 26 249 1848753 77733042 = (4881277, 230092586) := by decide +kernel
private theorem projectionUG205_61_61_26_37_3 : pluckerChunk 205 61 61 26 266 37 31 cML_projectionUG205_61_61_26_37 rIL_projectionUG205_61_61_26_37 972 26 223 4881277 230092586 = (7433515, 420056360) := by decide +kernel
private theorem projectionUG205_61_61_26_37_4 : pluckerChunk 205 61 61 26 266 37 31 cML_projectionUG205_61_61_26_37 rIL_projectionUG205_61_61_26_37 972 26 197 7433515 420056360 = (9328681, 610336502) := by decide +kernel
private theorem projectionUG205_61_61_26_37_5 : pluckerChunk 205 61 61 26 266 37 31 cML_projectionUG205_61_61_26_37 rIL_projectionUG205_61_61_26_37 972 26 171 9328681 610336502 = (10566775, 766765268) := by decide +kernel
private theorem projectionUG205_61_61_26_37_6 : pluckerChunk 205 61 61 26 266 37 31 cML_projectionUG205_61_61_26_37 rIL_projectionUG205_61_61_26_37 972 26 145 10566775 766765268 = (11150198, 855530696) := by decide +kernel
private theorem projectionUG205_61_61_26_37_7 : pluckerChunk 205 61 61 26 266 37 31 cML_projectionUG205_61_61_26_37 rIL_projectionUG205_61_61_26_37 972 26 119 11150198 855530696 = (11231191, 869841012) := by decide +kernel
private theorem projectionUG205_61_61_26_37_8 : pluckerChunk 205 61 61 26 266 37 31 cML_projectionUG205_61_61_26_37 rIL_projectionUG205_61_61_26_37 972 26 93 11231191 869841012 = (11231191, 869841012) := by decide +kernel
private theorem projectionUG205_61_61_26_37_9 : pluckerChunk 205 61 61 26 266 37 31 cML_projectionUG205_61_61_26_37 rIL_projectionUG205_61_61_26_37 972 26 67 11231191 869841012 = (11231191, 869841012) := by decide +kernel
private theorem projectionUG205_61_61_26_37_10 : pluckerChunk 205 61 61 26 266 37 31 cML_projectionUG205_61_61_26_37 rIL_projectionUG205_61_61_26_37 972 26 41 11231191 869841012 = (11231191, 869841012) := by decide +kernel
private theorem projectionUG205_61_61_26_37_11 : pluckerChunk 205 61 61 26 266 37 31 cML_projectionUG205_61_61_26_37 rIL_projectionUG205_61_61_26_37 972 26 15 11231191 869841012 = (11231191, 869841012) := by decide +kernel
private theorem projectionUG205_61_61_26_37_12 : pluckerChunk 205 61 61 26 266 37 31 cML_projectionUG205_61_61_26_37 rIL_projectionUG205_61_61_26_37 972 15 0 11231191 869841012 = (11231191, 869841012) := by decide +kernel
theorem projectionUG205_61_61_26_37 : pluckerUGFast 205 61 61 26 266 37 = (11231191, 869841012) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG205_61_61_26_37 root_projectionUG205_61_61_26_37 cm_projectionUG205_61_61_26_37 rl_projectionUG205_61_61_26_37
  rw [show 61 + 266 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_37_0]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_37_1]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_37_2]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_37_3]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_37_4]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_37_5]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_37_6]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_37_7]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_37_8]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_37_9]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_37_10]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_37_11]
  exact projectionUG205_61_61_26_37_12
private def cML_projectionUG205_61_61_26_43 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 647, 672, 696, 719, 741, 762, 782, 801, 819, 836, 852, 867, 881, 894, 906, 917, 927, 936, 944, 951, 957, 962, 966, 969, 971]
private def rIL_projectionUG205_61_61_26_43 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_projectionUG205_61_61_26_43 : cFastB 61 61 26 266 61 61 = 972 := by decide +kernel
private theorem root_projectionUG205_61_61_26_43 : Nat.sqrt 972 = 31 := by decide +kernel
private theorem cm_projectionUG205_61_61_26_43 : buildCMid 61 61 26 266 (nmin (205 + 1) 61) 0 = cML_projectionUG205_61_61_26_43 := by decide +kernel
private theorem rl_projectionUG205_61_61_26_43 : buildRInf 43 972 200 1 = rIL_projectionUG205_61_61_26_43 := by decide +kernel
private theorem projectionUG205_61_61_26_43_0 : pluckerChunk 205 61 61 26 266 43 31 cML_projectionUG205_61_61_26_43 rIL_projectionUG205_61_61_26_43 972 26 301 0 0 = (260855, 11955600) := by decide +kernel
private theorem projectionUG205_61_61_26_43_1 : pluckerChunk 205 61 61 26 266 43 31 cML_projectionUG205_61_61_26_43 rIL_projectionUG205_61_61_26_43 972 26 275 260855 11955600 = (1772235, 85155018) := by decide +kernel
private theorem projectionUG205_61_61_26_43_2 : pluckerChunk 205 61 61 26 266 43 31 cML_projectionUG205_61_61_26_43 rIL_projectionUG205_61_61_26_43 972 26 249 1772235 85155018 = (4660417, 247598642) := by decide +kernel
private theorem projectionUG205_61_61_26_43_3 : pluckerChunk 205 61 61 26 266 43 31 cML_projectionUG205_61_61_26_43 rIL_projectionUG205_61_61_26_43 972 26 223 4660417 247598642 = (7061023, 440668064) := by decide +kernel
private theorem projectionUG205_61_61_26_43_4 : pluckerChunk 205 61 61 26 266 43 31 cML_projectionUG205_61_61_26_43 rIL_projectionUG205_61_61_26_43 972 26 197 7061023 440668064 = (8804557, 626168990) := by decide +kernel
private theorem projectionUG205_61_61_26_43_5 : pluckerChunk 205 61 61 26 266 43 31 cML_projectionUG205_61_61_26_43 rIL_projectionUG205_61_61_26_43 972 26 171 8804557 626168990 = (9891019, 769933676) := by decide +kernel
private theorem projectionUG205_61_61_26_43_6 : pluckerChunk 205 61 61 26 266 43 31 cML_projectionUG205_61_61_26_43 rIL_projectionUG205_61_61_26_43 972 26 145 9891019 769933676 = (10330409, 839367786) := by decide +kernel
private theorem projectionUG205_61_61_26_43_7 : pluckerChunk 205 61 61 26 266 43 31 cML_projectionUG205_61_61_26_43 rIL_projectionUG205_61_61_26_43 972 26 119 10330409 839367786 = (10363033, 845325834) := by decide +kernel
private theorem projectionUG205_61_61_26_43_8 : pluckerChunk 205 61 61 26 266 43 31 cML_projectionUG205_61_61_26_43 rIL_projectionUG205_61_61_26_43 972 26 93 10363033 845325834 = (10363033, 845325834) := by decide +kernel
private theorem projectionUG205_61_61_26_43_9 : pluckerChunk 205 61 61 26 266 43 31 cML_projectionUG205_61_61_26_43 rIL_projectionUG205_61_61_26_43 972 26 67 10363033 845325834 = (10363033, 845325834) := by decide +kernel
private theorem projectionUG205_61_61_26_43_10 : pluckerChunk 205 61 61 26 266 43 31 cML_projectionUG205_61_61_26_43 rIL_projectionUG205_61_61_26_43 972 26 41 10363033 845325834 = (10363033, 845325834) := by decide +kernel
private theorem projectionUG205_61_61_26_43_11 : pluckerChunk 205 61 61 26 266 43 31 cML_projectionUG205_61_61_26_43 rIL_projectionUG205_61_61_26_43 972 26 15 10363033 845325834 = (10363033, 845325834) := by decide +kernel
private theorem projectionUG205_61_61_26_43_12 : pluckerChunk 205 61 61 26 266 43 31 cML_projectionUG205_61_61_26_43 rIL_projectionUG205_61_61_26_43 972 15 0 10363033 845325834 = (10363033, 845325834) := by decide +kernel
theorem projectionUG205_61_61_26_43 : pluckerUGFast 205 61 61 26 266 43 = (10363033, 845325834) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG205_61_61_26_43 root_projectionUG205_61_61_26_43 cm_projectionUG205_61_61_26_43 rl_projectionUG205_61_61_26_43
  rw [show 61 + 266 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_43_0]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_43_1]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_43_2]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_43_3]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_43_4]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_43_5]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_43_6]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_43_7]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_43_8]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_43_9]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_43_10]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, projectionUG205_61_61_26_43_11]
  exact projectionUG205_61_61_26_43_12

end Koala7000.MiddleBanks
