import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part28
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats206_63_63_26 : triStatsFast 206 63 63 26 = (180063, 21289671, 7252245) := by decide +kernel

private theorem projectionRank151_206_63_63_26_0 : triRankChunk 151 63 63 26 70 137 0 = 472174 := by decide +kernel
private theorem projectionRank151_206_63_63_26_1 : triRankChunk 151 63 63 26 70 67 472174 = 4114218 := by decide +kernel
private theorem projectionRank151_206_63_63_26_2 : triRankChunk 151 63 63 26 67 0 4114218 = 7931280 := by decide +kernel
theorem projectionRank151_206_63_63_26 : triRankFastB 151 206 63 63 26 = 7931280 := by
  apply triRankFastB_of_chunk
  rw [show 206 + 1 = 70 + 137 by decide, triRankChunk_add, Nat.zero_add, projectionRank151_206_63_63_26_0]
  rw [show 137 = 70 + 67 by decide, triRankChunk_add, Nat.zero_add, projectionRank151_206_63_63_26_1]
  exact projectionRank151_206_63_63_26_2
private def cML_projectionUG206_63_63_26_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 648, 675, 701, 726, 750, 773, 795, 816, 836, 855, 873, 890, 906, 921, 935, 948, 960, 971, 981, 990, 998, 1005, 1011, 1016, 1020, 1023, 1025]
private def rIL_projectionUG206_63_63_26_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006]
private theorem cMF_projectionUG206_63_63_26_3 : cFastB 63 63 26 269 63 63 = 1026 := by decide +kernel
private theorem root_projectionUG206_63_63_26_3 : Nat.sqrt 1026 = 32 := by decide +kernel
private theorem cm_projectionUG206_63_63_26_3 : buildCMid 63 63 26 269 (nmin (206 + 1) 63) 0 = cML_projectionUG206_63_63_26_3 := by decide +kernel
private theorem rl_projectionUG206_63_63_26_3 : buildRInf 3 1026 200 1 = rIL_projectionUG206_63_63_26_3 := by decide +kernel
private theorem projectionUG206_63_63_26_3_0 : pluckerChunk 206 63 63 26 269 3 32 cML_projectionUG206_63_63_26_3 rIL_projectionUG206_63_63_26_3 1026 26 306 0 0 = (331744, 1933532) := by decide +kernel
private theorem projectionUG206_63_63_26_3_1 : pluckerChunk 206 63 63 26 269 3 32 cML_projectionUG206_63_63_26_3 rIL_projectionUG206_63_63_26_3 1026 26 280 331744 1933532 = (2295108, 18432735) := by decide +kernel
private theorem projectionUG206_63_63_26_3_2 : pluckerChunk 206 63 63 26 269 3 32 cML_projectionUG206_63_63_26_3 rIL_projectionUG206_63_63_26_3 1026 26 254 2295108 18432735 = (6368552, 71914622) := by decide +kernel
private theorem projectionUG206_63_63_26_3_3 : pluckerChunk 206 63 63 26 269 3 32 cML_projectionUG206_63_63_26_3 rIL_projectionUG206_63_63_26_3 1026 26 228 6368552 71914622 = (10280811, 183954702) := by decide +kernel
private theorem projectionUG206_63_63_26_3_4 : pluckerChunk 206 63 63 26 269 3 32 cML_projectionUG206_63_63_26_3 rIL_projectionUG206_63_63_26_3 1026 26 202 10280811 183954702 = (13554044, 354904538) := by decide +kernel
private theorem projectionUG206_63_63_26_3_5 : pluckerChunk 206 63 63 26 269 3 32 cML_projectionUG206_63_63_26_3 rIL_projectionUG206_63_63_26_3 1026 26 176 13554044 354904538 = (16134778, 556247121) := by decide +kernel
private theorem projectionUG206_63_63_26_3_6 : pluckerChunk 206 63 63 26 269 3 32 cML_projectionUG206_63_63_26_3 rIL_projectionUG206_63_63_26_3 1026 26 150 16134778 556247121 = (18021936, 752032308) := by decide +kernel
private theorem projectionUG206_63_63_26_3_7 : pluckerChunk 206 63 63 26 269 3 32 cML_projectionUG206_63_63_26_3 rIL_projectionUG206_63_63_26_3 1026 26 124 18021936 752032308 = (19215557, 906199763) := by decide +kernel
private theorem projectionUG206_63_63_26_3_8 : pluckerChunk 206 63 63 26 269 3 32 cML_projectionUG206_63_63_26_3 rIL_projectionUG206_63_63_26_3 1026 26 98 19215557 906199763 = (19749493, 988315124) := by decide +kernel
private theorem projectionUG206_63_63_26_3_9 : pluckerChunk 206 63 63 26 269 3 32 cML_projectionUG206_63_63_26_3 rIL_projectionUG206_63_63_26_3 1026 26 72 19749493 988315124 = (19840649, 1004457133) := by decide +kernel
private theorem projectionUG206_63_63_26_3_10 : pluckerChunk 206 63 63 26 269 3 32 cML_projectionUG206_63_63_26_3 rIL_projectionUG206_63_63_26_3 1026 26 46 19840649 1004457133 = (19840649, 1004457133) := by decide +kernel
private theorem projectionUG206_63_63_26_3_11 : pluckerChunk 206 63 63 26 269 3 32 cML_projectionUG206_63_63_26_3 rIL_projectionUG206_63_63_26_3 1026 26 20 19840649 1004457133 = (19840649, 1004457133) := by decide +kernel
private theorem projectionUG206_63_63_26_3_12 : pluckerChunk 206 63 63 26 269 3 32 cML_projectionUG206_63_63_26_3 rIL_projectionUG206_63_63_26_3 1026 20 0 19840649 1004457133 = (19840649, 1004457133) := by decide +kernel
theorem projectionUG206_63_63_26_3 : pluckerUGFast 206 63 63 26 269 3 = (19840649, 1004457133) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG206_63_63_26_3 root_projectionUG206_63_63_26_3 cm_projectionUG206_63_63_26_3 rl_projectionUG206_63_63_26_3
  rw [show 63 + 269 = 26 + 306 by decide, pluckerChunk_add, Nat.zero_add, projectionUG206_63_63_26_3_0]
  rw [show 306 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, projectionUG206_63_63_26_3_1]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, projectionUG206_63_63_26_3_2]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, projectionUG206_63_63_26_3_3]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, projectionUG206_63_63_26_3_4]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, projectionUG206_63_63_26_3_5]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, projectionUG206_63_63_26_3_6]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, projectionUG206_63_63_26_3_7]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, projectionUG206_63_63_26_3_8]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, projectionUG206_63_63_26_3_9]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, projectionUG206_63_63_26_3_10]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, projectionUG206_63_63_26_3_11]
  exact projectionUG206_63_63_26_3_12
private def cML_projectionUG206_63_63_26_89 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 648, 675, 701, 726, 750, 773, 795, 816, 836, 855, 873, 890, 906, 921, 935, 948, 960, 971, 981, 990, 998, 1005, 1011, 1016, 1020, 1023, 1025]
private def rIL_projectionUG206_63_63_26_89 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem cMF_projectionUG206_63_63_26_89 : cFastB 63 63 26 269 63 63 = 1026 := by decide +kernel
private theorem root_projectionUG206_63_63_26_89 : Nat.sqrt 1026 = 32 := by decide +kernel
private theorem cm_projectionUG206_63_63_26_89 : buildCMid 63 63 26 269 (nmin (206 + 1) 63) 0 = cML_projectionUG206_63_63_26_89 := by decide +kernel
private theorem rl_projectionUG206_63_63_26_89 : buildRInf 89 1026 200 1 = rIL_projectionUG206_63_63_26_89 := by decide +kernel
private theorem projectionUG206_63_63_26_89_0 : pluckerChunk 206 63 63 26 269 89 32 cML_projectionUG206_63_63_26_89 rIL_projectionUG206_63_63_26_89 1026 26 306 0 0 = (183050, 16811360) := by decide +kernel
private theorem projectionUG206_63_63_26_89_1 : pluckerChunk 206 63 63 26 269 89 32 cML_projectionUG206_63_63_26_89 rIL_projectionUG206_63_63_26_89 1026 26 280 183050 16811360 = (1198350, 112750053) := by decide +kernel
private theorem projectionUG206_63_63_26_89_2 : pluckerChunk 206 63 63 26 269 89 32 cML_projectionUG206_63_63_26_89 rIL_projectionUG206_63_63_26_89 1026 26 254 1198350 112750053 = (3073978, 302997191) := by decide +kernel
private theorem projectionUG206_63_63_26_89_3 : pluckerChunk 206 63 63 26 269 89 32 cML_projectionUG206_63_63_26_89 rIL_projectionUG206_63_63_26_89 1026 26 228 3073978 302997191 = (4425094, 471580502) := by decide +kernel
private theorem projectionUG206_63_63_26_89_4 : pluckerChunk 206 63 63 26 269 89 32 cML_projectionUG206_63_63_26_89 rIL_projectionUG206_63_63_26_89 1026 26 202 4425094 471580502 = (5084419, 570924432) := by decide +kernel
private theorem projectionUG206_63_63_26_89_5 : pluckerChunk 206 63 63 26 269 89 32 cML_projectionUG206_63_63_26_89 rIL_projectionUG206_63_63_26_89 1026 26 176 5084419 570924432 = (5191129, 589657244) := by decide +kernel
private theorem projectionUG206_63_63_26_89_6 : pluckerChunk 206 63 63 26 269 89 32 cML_projectionUG206_63_63_26_89 rIL_projectionUG206_63_63_26_89 1026 26 150 5191129 589657244 = (5191129, 589657244) := by decide +kernel
private theorem projectionUG206_63_63_26_89_7 : pluckerChunk 206 63 63 26 269 89 32 cML_projectionUG206_63_63_26_89 rIL_projectionUG206_63_63_26_89 1026 26 124 5191129 589657244 = (5191129, 589657244) := by decide +kernel
private theorem projectionUG206_63_63_26_89_8 : pluckerChunk 206 63 63 26 269 89 32 cML_projectionUG206_63_63_26_89 rIL_projectionUG206_63_63_26_89 1026 26 98 5191129 589657244 = (5191129, 589657244) := by decide +kernel
private theorem projectionUG206_63_63_26_89_9 : pluckerChunk 206 63 63 26 269 89 32 cML_projectionUG206_63_63_26_89 rIL_projectionUG206_63_63_26_89 1026 26 72 5191129 589657244 = (5191129, 589657244) := by decide +kernel
private theorem projectionUG206_63_63_26_89_10 : pluckerChunk 206 63 63 26 269 89 32 cML_projectionUG206_63_63_26_89 rIL_projectionUG206_63_63_26_89 1026 26 46 5191129 589657244 = (5191129, 589657244) := by decide +kernel
private theorem projectionUG206_63_63_26_89_11 : pluckerChunk 206 63 63 26 269 89 32 cML_projectionUG206_63_63_26_89 rIL_projectionUG206_63_63_26_89 1026 26 20 5191129 589657244 = (5191129, 589657244) := by decide +kernel
private theorem projectionUG206_63_63_26_89_12 : pluckerChunk 206 63 63 26 269 89 32 cML_projectionUG206_63_63_26_89 rIL_projectionUG206_63_63_26_89 1026 20 0 5191129 589657244 = (5191129, 589657244) := by decide +kernel
theorem projectionUG206_63_63_26_89 : pluckerUGFast 206 63 63 26 269 89 = (5191129, 589657244) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG206_63_63_26_89 root_projectionUG206_63_63_26_89 cm_projectionUG206_63_63_26_89 rl_projectionUG206_63_63_26_89
  rw [show 63 + 269 = 26 + 306 by decide, pluckerChunk_add, Nat.zero_add, projectionUG206_63_63_26_89_0]
  rw [show 306 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, projectionUG206_63_63_26_89_1]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, projectionUG206_63_63_26_89_2]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, projectionUG206_63_63_26_89_3]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, projectionUG206_63_63_26_89_4]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, projectionUG206_63_63_26_89_5]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, projectionUG206_63_63_26_89_6]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, projectionUG206_63_63_26_89_7]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, projectionUG206_63_63_26_89_8]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, projectionUG206_63_63_26_89_9]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, projectionUG206_63_63_26_89_10]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, projectionUG206_63_63_26_89_11]
  exact projectionUG206_63_63_26_89_12
theorem projectionStats208_57_53_20 : triStatsFast 208 57 53 20 = (142499, 16767497, 5056077) := by decide +kernel

private theorem projectionRank151_208_57_53_20_0 : triRankChunk 151 57 53 20 70 139 0 = 286752 := by decide +kernel
private theorem projectionRank151_208_57_53_20_1 : triRankChunk 151 57 53 20 70 69 286752 = 2965768 := by decide +kernel
private theorem projectionRank151_208_57_53_20_2 : triRankChunk 151 57 53 20 69 0 2965768 = 6336620 := by decide +kernel
theorem projectionRank151_208_57_53_20 : triRankFastB 151 208 57 53 20 = 6336620 := by
  apply triRankFastB_of_chunk
  rw [show 208 + 1 = 70 + 139 by decide, triRankChunk_add, Nat.zero_add, projectionRank151_208_57_53_20_0]
  rw [show 139 = 70 + 69 by decide, triRankChunk_add, Nat.zero_add, projectionRank151_208_57_53_20_1]
  exact projectionRank151_208_57_53_20_2
private def cML_projectionUG208_57_53_20_20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 462, 483, 504, 525, 546, 567, 588, 608, 627, 645, 662, 678, 693, 707, 720, 732, 743, 753, 762, 770, 777, 783]
private def rIL_projectionUG208_57_53_20_20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776]
private theorem cMF_projectionUG208_57_53_20_20 : cFastB 57 53 20 265 53 57 = 788 := by decide +kernel
private theorem root_projectionUG208_57_53_20_20 : Nat.sqrt 788 = 28 := by decide +kernel
private theorem cm_projectionUG208_57_53_20_20 : buildCMid 57 53 20 265 (nmin (208 + 1) 53) 0 = cML_projectionUG208_57_53_20_20 := by decide +kernel
private theorem rl_projectionUG208_57_53_20_20 : buildRInf 20 788 200 1 = rIL_projectionUG208_57_53_20_20 := by decide +kernel
private theorem projectionUG208_57_53_20_20_0 : pluckerChunk 208 57 53 20 265 20 28 cML_projectionUG208_57_53_20_20 rIL_projectionUG208_57_53_20_20 788 26 296 0 0 = (305809, 6981505) := by decide +kernel
private theorem projectionUG208_57_53_20_20_1 : pluckerChunk 208 57 53 20 265 20 28 cML_projectionUG208_57_53_20_20 rIL_projectionUG208_57_53_20_20 788 26 270 305809 6981505 = (2082477, 52364838) := by decide +kernel
private theorem projectionUG208_57_53_20_20_2 : pluckerChunk 208 57 53 20 265 20 28 cML_projectionUG208_57_53_20_20 rIL_projectionUG208_57_53_20_20 788 26 244 2082477 52364838 = (5006468, 158659635) := by decide +kernel
private theorem projectionUG208_57_53_20_20_3 : pluckerChunk 208 57 53 20 265 20 28 cML_projectionUG208_57_53_20_20 rIL_projectionUG208_57_53_20_20 788 26 218 5006468 158659635 = (7445502, 309071650) := by decide +kernel
private theorem projectionUG208_57_53_20_20_4 : pluckerChunk 208 57 53 20 265 20 28 cML_projectionUG208_57_53_20_20 rIL_projectionUG208_57_53_20_20 788 26 192 7445502 309071650 = (9351848, 476134221) := by decide +kernel
private theorem projectionUG208_57_53_20_20_5 : pluckerChunk 208 57 53 20 265 20 28 cML_projectionUG208_57_53_20_20 rIL_projectionUG208_57_53_20_20 788 26 166 9351848 476134221 = (10725506, 632147572) := by decide +kernel
private theorem projectionUG208_57_53_20_20_6 : pluckerChunk 208 57 53 20 265 20 28 cML_projectionUG208_57_53_20_20 rIL_projectionUG208_57_53_20_20 788 26 140 10725506 632147572 = (11566476, 749411927) := by decide +kernel
private theorem projectionUG208_57_53_20_20_7 : pluckerChunk 208 57 53 20 265 20 28 cML_projectionUG208_57_53_20_20 rIL_projectionUG208_57_53_20_20 788 26 114 11566476 749411927 = (11884758, 801894155) := by decide +kernel
private theorem projectionUG208_57_53_20_20_8 : pluckerChunk 208 57 53 20 265 20 28 cML_projectionUG208_57_53_20_20 rIL_projectionUG208_57_53_20_20 788 26 88 11884758 801894155 = (11902272, 805207850) := by decide +kernel
private theorem projectionUG208_57_53_20_20_9 : pluckerChunk 208 57 53 20 265 20 28 cML_projectionUG208_57_53_20_20 rIL_projectionUG208_57_53_20_20 788 26 62 11902272 805207850 = (11902272, 805207850) := by decide +kernel
private theorem projectionUG208_57_53_20_20_10 : pluckerChunk 208 57 53 20 265 20 28 cML_projectionUG208_57_53_20_20 rIL_projectionUG208_57_53_20_20 788 26 36 11902272 805207850 = (11902272, 805207850) := by decide +kernel
private theorem projectionUG208_57_53_20_20_11 : pluckerChunk 208 57 53 20 265 20 28 cML_projectionUG208_57_53_20_20 rIL_projectionUG208_57_53_20_20 788 26 10 11902272 805207850 = (11902272, 805207850) := by decide +kernel
private theorem projectionUG208_57_53_20_20_12 : pluckerChunk 208 57 53 20 265 20 28 cML_projectionUG208_57_53_20_20 rIL_projectionUG208_57_53_20_20 788 10 0 11902272 805207850 = (11902272, 805207850) := by decide +kernel
theorem projectionUG208_57_53_20_20 : pluckerUGFast 208 57 53 20 265 20 = (11902272, 805207850) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG208_57_53_20_20 root_projectionUG208_57_53_20_20 cm_projectionUG208_57_53_20_20 rl_projectionUG208_57_53_20_20
  rw [show 57 + 265 = 26 + 296 by decide, pluckerChunk_add, Nat.zero_add, projectionUG208_57_53_20_20_0]
  rw [show 296 = 26 + 270 by decide, pluckerChunk_add, Nat.zero_add, projectionUG208_57_53_20_20_1]
  rw [show 270 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, projectionUG208_57_53_20_20_2]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, projectionUG208_57_53_20_20_3]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, projectionUG208_57_53_20_20_4]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, projectionUG208_57_53_20_20_5]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, projectionUG208_57_53_20_20_6]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, projectionUG208_57_53_20_20_7]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, projectionUG208_57_53_20_20_8]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, projectionUG208_57_53_20_20_9]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, projectionUG208_57_53_20_20_10]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, projectionUG208_57_53_20_20_11]
  exact projectionUG208_57_53_20_20_12
private def cML_projectionUG208_57_53_20_53 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 462, 483, 504, 525, 546, 567, 588, 608, 627, 645, 662, 678, 693, 707, 720, 732, 743, 753, 762, 770, 777, 783]
private def rIL_projectionUG208_57_53_20_53 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768]
private theorem cMF_projectionUG208_57_53_20_53 : cFastB 57 53 20 265 53 57 = 788 := by decide +kernel
private theorem root_projectionUG208_57_53_20_53 : Nat.sqrt 788 = 28 := by decide +kernel
private theorem cm_projectionUG208_57_53_20_53 : buildCMid 57 53 20 265 (nmin (208 + 1) 53) 0 = cML_projectionUG208_57_53_20_53 := by decide +kernel
private theorem rl_projectionUG208_57_53_20_53 : buildRInf 53 788 200 1 = rIL_projectionUG208_57_53_20_53 := by decide +kernel
private theorem projectionUG208_57_53_20_53_0 : pluckerChunk 208 57 53 20 265 53 28 cML_projectionUG208_57_53_20_53 rIL_projectionUG208_57_53_20_53 788 26 296 0 0 = (248752, 13888636) := by decide +kernel
private theorem projectionUG208_57_53_20_53_1 : pluckerChunk 208 57 53 20 265 53 28 cML_projectionUG208_57_53_20_53 rIL_projectionUG208_57_53_20_53 788 26 270 248752 13888636 = (1665753, 96883950) := by decide +kernel
private theorem projectionUG208_57_53_20_53_2 : pluckerChunk 208 57 53 20 265 53 28 cML_projectionUG208_57_53_20_53 rIL_projectionUG208_57_53_20_53 788 26 244 1665753 96883950 = (3916129, 253672541) := by decide +kernel
private theorem projectionUG208_57_53_20_53_3 : pluckerChunk 208 57 53 20 265 53 28 cML_projectionUG208_57_53_20_53 rIL_projectionUG208_57_53_20_53 788 26 218 3916129 253672541 = (5670037, 420477556) := by decide +kernel
private theorem projectionUG208_57_53_20_53_4 : pluckerChunk 208 57 53 20 265 53 28 cML_projectionUG208_57_53_20_53 rIL_projectionUG208_57_53_20_53 788 26 192 5670037 420477556 = (6891257, 568306575) := by decide +kernel
private theorem projectionUG208_57_53_20_53_5 : pluckerChunk 208 57 53 20 265 53 28 cML_projectionUG208_57_53_20_53 rIL_projectionUG208_57_53_20_53 788 26 166 6891257 568306575 = (7579789, 669459741) := by decide +kernel
private theorem projectionUG208_57_53_20_53_6 : pluckerChunk 208 57 53 20 265 53 28 cML_projectionUG208_57_53_20_53 rIL_projectionUG208_57_53_20_53 788 26 140 7579789 669459741 = (7768848, 701993412) := by decide +kernel
private theorem projectionUG208_57_53_20_53_7 : pluckerChunk 208 57 53 20 265 53 28 cML_projectionUG208_57_53_20_53 rIL_projectionUG208_57_53_20_53 788 26 114 7768848 701993412 = (7770069, 702236186) := by decide +kernel
private theorem projectionUG208_57_53_20_53_8 : pluckerChunk 208 57 53 20 265 53 28 cML_projectionUG208_57_53_20_53 rIL_projectionUG208_57_53_20_53 788 26 88 7770069 702236186 = (7770069, 702236186) := by decide +kernel
private theorem projectionUG208_57_53_20_53_9 : pluckerChunk 208 57 53 20 265 53 28 cML_projectionUG208_57_53_20_53 rIL_projectionUG208_57_53_20_53 788 26 62 7770069 702236186 = (7770069, 702236186) := by decide +kernel
private theorem projectionUG208_57_53_20_53_10 : pluckerChunk 208 57 53 20 265 53 28 cML_projectionUG208_57_53_20_53 rIL_projectionUG208_57_53_20_53 788 26 36 7770069 702236186 = (7770069, 702236186) := by decide +kernel
private theorem projectionUG208_57_53_20_53_11 : pluckerChunk 208 57 53 20 265 53 28 cML_projectionUG208_57_53_20_53 rIL_projectionUG208_57_53_20_53 788 26 10 7770069 702236186 = (7770069, 702236186) := by decide +kernel
private theorem projectionUG208_57_53_20_53_12 : pluckerChunk 208 57 53 20 265 53 28 cML_projectionUG208_57_53_20_53 rIL_projectionUG208_57_53_20_53 788 10 0 7770069 702236186 = (7770069, 702236186) := by decide +kernel
theorem projectionUG208_57_53_20_53 : pluckerUGFast 208 57 53 20 265 53 = (7770069, 702236186) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG208_57_53_20_53 root_projectionUG208_57_53_20_53 cm_projectionUG208_57_53_20_53 rl_projectionUG208_57_53_20_53
  rw [show 57 + 265 = 26 + 296 by decide, pluckerChunk_add, Nat.zero_add, projectionUG208_57_53_20_53_0]
  rw [show 296 = 26 + 270 by decide, pluckerChunk_add, Nat.zero_add, projectionUG208_57_53_20_53_1]
  rw [show 270 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, projectionUG208_57_53_20_53_2]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, projectionUG208_57_53_20_53_3]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, projectionUG208_57_53_20_53_4]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, projectionUG208_57_53_20_53_5]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, projectionUG208_57_53_20_53_6]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, projectionUG208_57_53_20_53_7]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, projectionUG208_57_53_20_53_8]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, projectionUG208_57_53_20_53_9]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, projectionUG208_57_53_20_53_10]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, projectionUG208_57_53_20_53_11]
  exact projectionUG208_57_53_20_53_12
theorem projectionStats209_65_65_27 : triStatsFast 209 65 65 27 = (193830, 23300186, 8058022) := by decide +kernel

private theorem projectionRank153_209_65_65_27_0 : triRankChunk 153 65 65 27 70 140 0 = 500551 := by decide +kernel
private theorem projectionRank153_209_65_65_27_1 : triRankChunk 153 65 65 27 70 70 500551 = 4317049 := by decide +kernel
private theorem projectionRank153_209_65_65_27_2 : triRankChunk 153 65 65 27 70 0 4317049 = 8608973 := by decide +kernel
theorem projectionRank153_209_65_65_27 : triRankFastB 153 209 65 65 27 = 8608973 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 70 + 140 by decide, triRankChunk_add, Nat.zero_add, projectionRank153_209_65_65_27_0]
  rw [show 140 = 70 + 70 by decide, triRankChunk_add, Nat.zero_add, projectionRank153_209_65_65_27_1]
  exact projectionRank153_209_65_65_27_2
private def cML_projectionUG209_65_65_27_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 686, 714, 741, 767, 792, 816, 839, 861, 882, 902, 921, 939, 956, 972, 987, 1001, 1014, 1026, 1037, 1047, 1056, 1064, 1071, 1077, 1082, 1086, 1089, 1091]
private def rIL_projectionUG209_65_65_27_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071]
private theorem cMF_projectionUG209_65_65_27_3 : cFastB 65 65 27 274 65 65 = 1092 := by decide +kernel
private theorem root_projectionUG209_65_65_27_3 : Nat.sqrt 1092 = 33 := by decide +kernel
private theorem cm_projectionUG209_65_65_27_3 : buildCMid 65 65 27 274 (nmin (209 + 1) 65) 0 = cML_projectionUG209_65_65_27_3 := by decide +kernel
private theorem rl_projectionUG209_65_65_27_3 : buildRInf 3 1092 200 1 = rIL_projectionUG209_65_65_27_3 := by decide +kernel
private theorem projectionUG209_65_65_27_3_0 : pluckerChunk 209 65 65 27 274 3 33 cML_projectionUG209_65_65_27_3 rIL_projectionUG209_65_65_27_3 1092 26 313 0 0 = (336931, 1963688) := by decide +kernel
private theorem projectionUG209_65_65_27_3_1 : pluckerChunk 209 65 65 27 274 3 33 cML_projectionUG209_65_65_27_3 rIL_projectionUG209_65_65_27_3 1092 26 287 336931 1963688 = (2333367, 18737646) := by decide +kernel
private theorem projectionUG209_65_65_27_3_2 : pluckerChunk 209 65 65 27 274 3 33 cML_projectionUG209_65_65_27_3 rIL_projectionUG209_65_65_27_3 1092 26 261 2333367 18737646 = (6636573, 73291382) := by decide +kernel
private theorem projectionUG209_65_65_27_3_3 : pluckerChunk 209 65 65 27 274 3 33 cML_projectionUG209_65_65_27_3 rIL_projectionUG209_65_65_27_3 1092 26 235 6636573 73291382 = (10903542, 188789999) := by decide +kernel
private theorem projectionUG209_65_65_27_3_4 : pluckerChunk 209 65 65 27 274 3 33 cML_projectionUG209_65_65_27_3 rIL_projectionUG209_65_65_27_3 1092 26 209 10903542 188789999 = (14508439, 368971583) := by decide +kernel
private theorem projectionUG209_65_65_27_3_5 : pluckerChunk 209 65 65 27 274 3 33 cML_projectionUG209_65_65_27_3 rIL_projectionUG209_65_65_27_3 1092 26 183 14508439 368971583 = (17377929, 586218899) := by decide +kernel
private theorem projectionUG209_65_65_27_3_6 : pluckerChunk 209 65 65 27 274 3 33 cML_projectionUG209_65_65_27_3 rIL_projectionUG209_65_65_27_3 1092 26 157 17377929 586218899 = (19509227, 802457623) := by decide +kernel
private theorem projectionUG209_65_65_27_3_7 : pluckerChunk 209 65 65 27 274 3 33 cML_projectionUG209_65_65_27_3 rIL_projectionUG209_65_65_27_3 1092 26 131 19509227 802457623 = (20902334, 979301912) := by decide +kernel
private theorem projectionUG209_65_65_27_3_8 : pluckerChunk 209 65 65 27 274 3 33 cML_projectionUG209_65_65_27_3 rIL_projectionUG209_65_65_27_3 1092 26 105 20902334 979301912 = (21580713, 1082230842) := by decide +kernel
private theorem projectionUG209_65_65_27_3_9 : pluckerChunk 209 65 65 27 274 3 33 cML_projectionUG209_65_65_27_3 rIL_projectionUG209_65_65_27_3 1092 26 79 21580713 1082230842 = (21734685, 1109261480) := by decide +kernel
private theorem projectionUG209_65_65_27_3_10 : pluckerChunk 209 65 65 27 274 3 33 cML_projectionUG209_65_65_27_3 rIL_projectionUG209_65_65_27_3 1092 26 53 21734685 1109261480 = (21735649, 1109454869) := by decide +kernel
private theorem projectionUG209_65_65_27_3_11 : pluckerChunk 209 65 65 27 274 3 33 cML_projectionUG209_65_65_27_3 rIL_projectionUG209_65_65_27_3 1092 26 27 21735649 1109454869 = (21735649, 1109454869) := by decide +kernel
private theorem projectionUG209_65_65_27_3_12 : pluckerChunk 209 65 65 27 274 3 33 cML_projectionUG209_65_65_27_3 rIL_projectionUG209_65_65_27_3 1092 26 1 21735649 1109454869 = (21735649, 1109454869) := by decide +kernel
private theorem projectionUG209_65_65_27_3_13 : pluckerChunk 209 65 65 27 274 3 33 cML_projectionUG209_65_65_27_3 rIL_projectionUG209_65_65_27_3 1092 1 0 21735649 1109454869 = (21735649, 1109454869) := by decide +kernel
theorem projectionUG209_65_65_27_3 : pluckerUGFast 209 65 65 27 274 3 = (21735649, 1109454869) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG209_65_65_27_3 root_projectionUG209_65_65_27_3 cm_projectionUG209_65_65_27_3 rl_projectionUG209_65_65_27_3
  rw [show 65 + 274 = 26 + 313 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_3_0]
  rw [show 313 = 26 + 287 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_3_1]
  rw [show 287 = 26 + 261 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_3_2]
  rw [show 261 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_3_3]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_3_4]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_3_5]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_3_6]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_3_7]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_3_8]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_3_9]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_3_10]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_3_11]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_3_12]
  exact projectionUG209_65_65_27_3_13
private def cML_projectionUG209_65_65_27_92 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 686, 714, 741, 767, 792, 816, 839, 861, 882, 902, 921, 939, 956, 972, 987, 1001, 1014, 1026, 1037, 1047, 1056, 1064, 1071, 1077, 1082, 1086, 1089, 1091]
private def rIL_projectionUG209_65_65_27_92 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem cMF_projectionUG209_65_65_27_92 : cFastB 65 65 27 274 65 65 = 1092 := by decide +kernel
private theorem root_projectionUG209_65_65_27_92 : Nat.sqrt 1092 = 33 := by decide +kernel
private theorem cm_projectionUG209_65_65_27_92 : buildCMid 65 65 27 274 (nmin (209 + 1) 65) 0 = cML_projectionUG209_65_65_27_92 := by decide +kernel
private theorem rl_projectionUG209_65_65_27_92 : buildRInf 92 1092 200 1 = rIL_projectionUG209_65_65_27_92 := by decide +kernel
private theorem projectionUG209_65_65_27_92_0 : pluckerChunk 209 65 65 27 274 92 33 cML_projectionUG209_65_65_27_92 rIL_projectionUG209_65_65_27_92 1092 26 313 0 0 = (183050, 17360510) := by decide +kernel
private theorem projectionUG209_65_65_27_92_1 : pluckerChunk 209 65 65 27 274 92 33 cML_projectionUG209_65_65_27_92 rIL_projectionUG209_65_65_27_92 1092 26 287 183050 17360510 = (1198350, 116345103) := by decide +kernel
private theorem projectionUG209_65_65_27_92_2 : pluckerChunk 209 65 65 27 274 92 33 cML_projectionUG209_65_65_27_92 rIL_projectionUG209_65_65_27_92 1092 26 261 1198350 116345103 = (3154364, 318950727) := by decide +kernel
private theorem projectionUG209_65_65_27_92_3 : pluckerChunk 209 65 65 27 274 92 33 cML_projectionUG209_65_65_27_92 rIL_projectionUG209_65_65_27_92 1092 26 235 3154364 318950727 = (4614654, 503018819) := by decide +kernel
private theorem projectionUG209_65_65_27_92_4 : pluckerChunk 209 65 65 27 274 92 33 cML_projectionUG209_65_65_27_92 rIL_projectionUG209_65_65_27_92 1092 26 209 4614654 503018819 = (5338537, 613058775) := by decide +kernel
private theorem projectionUG209_65_65_27_92_5 : pluckerChunk 209 65 65 27 274 92 33 cML_projectionUG209_65_65_27_92 rIL_projectionUG209_65_65_27_92 1092 26 183 5338537 613058775 = (5465248, 635504393) := by decide +kernel
private theorem projectionUG209_65_65_27_92_6 : pluckerChunk 209 65 65 27 274 92 33 cML_projectionUG209_65_65_27_92 rIL_projectionUG209_65_65_27_92 1092 26 157 5465248 635504393 = (5465248, 635504393) := by decide +kernel
private theorem projectionUG209_65_65_27_92_7 : pluckerChunk 209 65 65 27 274 92 33 cML_projectionUG209_65_65_27_92 rIL_projectionUG209_65_65_27_92 1092 26 131 5465248 635504393 = (5465248, 635504393) := by decide +kernel
private theorem projectionUG209_65_65_27_92_8 : pluckerChunk 209 65 65 27 274 92 33 cML_projectionUG209_65_65_27_92 rIL_projectionUG209_65_65_27_92 1092 26 105 5465248 635504393 = (5465248, 635504393) := by decide +kernel
private theorem projectionUG209_65_65_27_92_9 : pluckerChunk 209 65 65 27 274 92 33 cML_projectionUG209_65_65_27_92 rIL_projectionUG209_65_65_27_92 1092 26 79 5465248 635504393 = (5465248, 635504393) := by decide +kernel
private theorem projectionUG209_65_65_27_92_10 : pluckerChunk 209 65 65 27 274 92 33 cML_projectionUG209_65_65_27_92 rIL_projectionUG209_65_65_27_92 1092 26 53 5465248 635504393 = (5465248, 635504393) := by decide +kernel
private theorem projectionUG209_65_65_27_92_11 : pluckerChunk 209 65 65 27 274 92 33 cML_projectionUG209_65_65_27_92 rIL_projectionUG209_65_65_27_92 1092 26 27 5465248 635504393 = (5465248, 635504393) := by decide +kernel
private theorem projectionUG209_65_65_27_92_12 : pluckerChunk 209 65 65 27 274 92 33 cML_projectionUG209_65_65_27_92 rIL_projectionUG209_65_65_27_92 1092 26 1 5465248 635504393 = (5465248, 635504393) := by decide +kernel
private theorem projectionUG209_65_65_27_92_13 : pluckerChunk 209 65 65 27 274 92 33 cML_projectionUG209_65_65_27_92 rIL_projectionUG209_65_65_27_92 1092 1 0 5465248 635504393 = (5465248, 635504393) := by decide +kernel
theorem projectionUG209_65_65_27_92 : pluckerUGFast 209 65 65 27 274 92 = (5465248, 635504393) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG209_65_65_27_92 root_projectionUG209_65_65_27_92 cm_projectionUG209_65_65_27_92 rl_projectionUG209_65_65_27_92
  rw [show 65 + 274 = 26 + 313 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_92_0]
  rw [show 313 = 26 + 287 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_92_1]
  rw [show 287 = 26 + 261 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_92_2]
  rw [show 261 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_92_3]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_92_4]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_92_5]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_92_6]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_92_7]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_92_8]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_92_9]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_92_10]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_92_11]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, projectionUG209_65_65_27_92_12]
  exact projectionUG209_65_65_27_92_13
theorem projectionStats221_62_58_22 : triStatsFast 221 62 58 22 = (178493, 22379877, 6905835) := by decide +kernel

private theorem projectionRank161_221_62_58_22_0 : triRankChunk 161 62 58 22 70 152 0 = 328783 := by decide +kernel
private theorem projectionRank161_221_62_58_22_1 : triRankChunk 161 62 58 22 70 82 328783 = 3344877 := by decide +kernel
private theorem projectionRank161_221_62_58_22_2 : triRankChunk 161 62 58 22 70 12 3344877 = 8405882 := by decide +kernel
private theorem projectionRank161_221_62_58_22_3 : triRankChunk 161 62 58 22 12 0 8405882 = 8461483 := by decide +kernel
theorem projectionRank161_221_62_58_22 : triRankFastB 161 221 62 58 22 = 8461483 := by
  apply triRankFastB_of_chunk
  rw [show 221 + 1 = 70 + 152 by decide, triRankChunk_add, Nat.zero_add, projectionRank161_221_62_58_22_0]
  rw [show 152 = 70 + 82 by decide, triRankChunk_add, Nat.zero_add, projectionRank161_221_62_58_22_1]
  rw [show 82 = 70 + 12 by decide, triRankChunk_add, Nat.zero_add, projectionRank161_221_62_58_22_2]
  exact projectionRank161_221_62_58_22_3
private def cML_projectionUG221_62_58_22_22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 552, 575, 598, 621, 644, 667, 690, 712, 733, 753, 772, 790, 807, 823, 838, 852, 865, 877, 888, 898, 907, 915, 922, 928]
private def rIL_projectionUG221_62_58_22_22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841, 881, 922]
private theorem cMF_projectionUG221_62_58_22_22 : cFastB 62 58 22 283 58 62 = 933 := by decide +kernel
private theorem root_projectionUG221_62_58_22_22 : Nat.sqrt 933 = 30 := by decide +kernel
private theorem cm_projectionUG221_62_58_22_22 : buildCMid 62 58 22 283 (nmin (221 + 1) 58) 0 = cML_projectionUG221_62_58_22_22 := by decide +kernel
private theorem rl_projectionUG221_62_58_22_22 : buildRInf 22 933 200 1 = rIL_projectionUG221_62_58_22_22 := by decide +kernel
private theorem projectionUG221_62_58_22_22_0 : pluckerChunk 221 62 58 22 283 22 30 cML_projectionUG221_62_58_22_22 rIL_projectionUG221_62_58_22_22 933 26 319 0 0 = (324828, 8065056) := by decide +kernel
private theorem projectionUG221_62_58_22_22_1 : pluckerChunk 221 62 58 22 283 22 30 cML_projectionUG221_62_58_22_22 rIL_projectionUG221_62_58_22_22 933 26 293 324828 8065056 = (2237907, 60567262) := by decide +kernel
private theorem projectionUG221_62_58_22_22_2 : pluckerChunk 221 62 58 22 283 22 30 cML_projectionUG221_62_58_22_22 rIL_projectionUG221_62_58_22_22 933 26 267 2237907 60567262 = (5857190, 188794700) := by decide +kernel
private theorem projectionUG221_62_58_22_22_3 : pluckerChunk 221 62 58 22 283 22 30 cML_projectionUG221_62_58_22_22 rIL_projectionUG221_62_58_22_22 933 26 241 5857190 188794700 = (9058453, 378606712) := by decide +kernel
private theorem projectionUG221_62_58_22_22_4 : pluckerChunk 221 62 58 22 283 22 30 cML_projectionUG221_62_58_22_22 rIL_projectionUG221_62_58_22_22 933 26 215 9058453 378606712 = (11629008, 597824724) := by decide +kernel
private theorem projectionUG221_62_58_22_22_5 : pluckerChunk 221 62 58 22 283 22 30 cML_projectionUG221_62_58_22_22 rIL_projectionUG221_62_58_22_22 933 26 189 11629008 597824724 = (13568855, 813651920) := by decide +kernel
private theorem projectionUG221_62_58_22_22_6 : pluckerChunk 221 62 58 22 283 22 30 cML_projectionUG221_62_58_22_22 rIL_projectionUG221_62_58_22_22 933 26 163 13568855 813651920 = (14877994, 993291484) := by decide +kernel
private theorem projectionUG221_62_58_22_22_7 : pluckerChunk 221 62 58 22 283 22 30 cML_projectionUG221_62_58_22_22 rIL_projectionUG221_62_58_22_22 933 26 137 14877994 993291484 = (15556835, 1104010563) := by decide +kernel
private theorem projectionUG221_62_58_22_22_8 : pluckerChunk 221 62 58 22 283 22 30 cML_projectionUG221_62_58_22_22 rIL_projectionUG221_62_58_22_22 933 26 111 15556835 1104010563 = (15696936, 1130381831) := by decide +kernel
private theorem projectionUG221_62_58_22_22_9 : pluckerChunk 221 62 58 22 283 22 30 cML_projectionUG221_62_58_22_22 rIL_projectionUG221_62_58_22_22 933 26 85 15696936 1130381831 = (15697010, 1130397904) := by decide +kernel
private theorem projectionUG221_62_58_22_22_10 : pluckerChunk 221 62 58 22 283 22 30 cML_projectionUG221_62_58_22_22 rIL_projectionUG221_62_58_22_22 933 26 59 15697010 1130397904 = (15697010, 1130397904) := by decide +kernel
private theorem projectionUG221_62_58_22_22_11 : pluckerChunk 221 62 58 22 283 22 30 cML_projectionUG221_62_58_22_22 rIL_projectionUG221_62_58_22_22 933 26 33 15697010 1130397904 = (15697010, 1130397904) := by decide +kernel
private theorem projectionUG221_62_58_22_22_12 : pluckerChunk 221 62 58 22 283 22 30 cML_projectionUG221_62_58_22_22 rIL_projectionUG221_62_58_22_22 933 26 7 15697010 1130397904 = (15697010, 1130397904) := by decide +kernel
private theorem projectionUG221_62_58_22_22_13 : pluckerChunk 221 62 58 22 283 22 30 cML_projectionUG221_62_58_22_22 rIL_projectionUG221_62_58_22_22 933 7 0 15697010 1130397904 = (15697010, 1130397904) := by decide +kernel
theorem projectionUG221_62_58_22_22 : pluckerUGFast 221 62 58 22 283 22 = (15697010, 1130397904) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG221_62_58_22_22 root_projectionUG221_62_58_22_22 cm_projectionUG221_62_58_22_22 rl_projectionUG221_62_58_22_22
  rw [show 62 + 283 = 26 + 319 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_22_0]
  rw [show 319 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_22_1]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_22_2]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_22_3]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_22_4]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_22_5]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_22_6]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_22_7]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_22_8]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_22_9]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_22_10]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_22_11]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_22_12]
  exact projectionUG221_62_58_22_22_13
private def cML_projectionUG221_62_58_22_58 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 552, 575, 598, 621, 644, 667, 690, 712, 733, 753, 772, 790, 807, 823, 838, 852, 865, 877, 888, 898, 907, 915, 922, 928]
private def rIL_projectionUG221_62_58_22_58 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_projectionUG221_62_58_22_58 : cFastB 62 58 22 283 58 62 = 933 := by decide +kernel
private theorem root_projectionUG221_62_58_22_58 : Nat.sqrt 933 = 30 := by decide +kernel
private theorem cm_projectionUG221_62_58_22_58 : buildCMid 62 58 22 283 (nmin (221 + 1) 58) 0 = cML_projectionUG221_62_58_22_58 := by decide +kernel
private theorem rl_projectionUG221_62_58_22_58 : buildRInf 58 933 200 1 = rIL_projectionUG221_62_58_22_58 := by decide +kernel
private theorem projectionUG221_62_58_22_58_0 : pluckerChunk 221 62 58 22 283 58 30 cML_projectionUG221_62_58_22_58 rIL_projectionUG221_62_58_22_58 933 26 319 0 0 = (262584, 15973572) := by decide +kernel
private theorem projectionUG221_62_58_22_58_1 : pluckerChunk 221 62 58 22 283 58 30 cML_projectionUG221_62_58_22_58 rIL_projectionUG221_62_58_22_58 933 26 293 262584 15973572 = (1780023, 112284646) := by decide +kernel
private theorem projectionUG221_62_58_22_58_2 : pluckerChunk 221 62 58 22 283 58 30 cML_projectionUG221_62_58_22_58 rIL_projectionUG221_62_58_22_58 933 26 267 1780023 112284646 = (4562480, 311801084) := by decide +kernel
private theorem projectionUG221_62_58_22_58_3 : pluckerChunk 221 62 58 22 283 58 30 cML_projectionUG221_62_58_22_58 rIL_projectionUG221_62_58_22_58 933 26 241 4562480 311801084 = (6879353, 533698032) := by decide +kernel
private theorem projectionUG221_62_58_22_58_4 : pluckerChunk 221 62 58 22 283 58 30 cML_projectionUG221_62_58_22_58 rIL_projectionUG221_62_58_22_58 933 26 215 6879353 533698032 = (8565518, 739012700) := by decide +kernel
private theorem projectionUG221_62_58_22_58_5 : pluckerChunk 221 62 58 22 283 58 30 cML_projectionUG221_62_58_22_58 rIL_projectionUG221_62_58_22_58 933 26 189 8565518 739012700 = (9620975, 894948272) := by decide +kernel
private theorem projectionUG221_62_58_22_58_6 : pluckerChunk 221 62 58 22 283 58 30 cML_projectionUG221_62_58_22_58 rIL_projectionUG221_62_58_22_58 933 26 163 9620975 894948272 = (10053869, 970106812) := by decide +kernel
private theorem projectionUG221_62_58_22_58_7 : pluckerChunk 221 62 58 22 283 58 30 cML_projectionUG221_62_58_22_58 rIL_projectionUG221_62_58_22_58 933 26 137 10053869 970106812 = (10087409, 976763797) := by decide +kernel
private theorem projectionUG221_62_58_22_58_8 : pluckerChunk 221 62 58 22 283 58 30 cML_projectionUG221_62_58_22_58 rIL_projectionUG221_62_58_22_58 933 26 111 10087409 976763797 = (10087409, 976763797) := by decide +kernel
private theorem projectionUG221_62_58_22_58_9 : pluckerChunk 221 62 58 22 283 58 30 cML_projectionUG221_62_58_22_58 rIL_projectionUG221_62_58_22_58 933 26 85 10087409 976763797 = (10087409, 976763797) := by decide +kernel
private theorem projectionUG221_62_58_22_58_10 : pluckerChunk 221 62 58 22 283 58 30 cML_projectionUG221_62_58_22_58 rIL_projectionUG221_62_58_22_58 933 26 59 10087409 976763797 = (10087409, 976763797) := by decide +kernel
private theorem projectionUG221_62_58_22_58_11 : pluckerChunk 221 62 58 22 283 58 30 cML_projectionUG221_62_58_22_58 rIL_projectionUG221_62_58_22_58 933 26 33 10087409 976763797 = (10087409, 976763797) := by decide +kernel
private theorem projectionUG221_62_58_22_58_12 : pluckerChunk 221 62 58 22 283 58 30 cML_projectionUG221_62_58_22_58 rIL_projectionUG221_62_58_22_58 933 26 7 10087409 976763797 = (10087409, 976763797) := by decide +kernel
private theorem projectionUG221_62_58_22_58_13 : pluckerChunk 221 62 58 22 283 58 30 cML_projectionUG221_62_58_22_58 rIL_projectionUG221_62_58_22_58 933 7 0 10087409 976763797 = (10087409, 976763797) := by decide +kernel
theorem projectionUG221_62_58_22_58 : pluckerUGFast 221 62 58 22 283 58 = (10087409, 976763797) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG221_62_58_22_58 root_projectionUG221_62_58_22_58 cm_projectionUG221_62_58_22_58 rl_projectionUG221_62_58_22_58
  rw [show 62 + 283 = 26 + 319 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_58_0]
  rw [show 319 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_58_1]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_58_2]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_58_3]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_58_4]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_58_5]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_58_6]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_58_7]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_58_8]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_58_9]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_58_10]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_58_11]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, projectionUG221_62_58_22_58_12]
  exact projectionUG221_62_58_22_58_13

end Koala7000.MiddleBanks
