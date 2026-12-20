import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part26
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats182_54_54_22 : triStatsFast 182 54 54 22 = (118404, 12322112, 4081396) := by decide +kernel

private theorem projectionRank133_182_54_54_22_0 : triRankChunk 133 54 54 22 70 113 0 = 385609 := by decide +kernel
private theorem projectionRank133_182_54_54_22_1 : triRankChunk 133 54 54 22 70 43 385609 = 3330999 := by decide +kernel
private theorem projectionRank133_182_54_54_22_2 : triRankChunk 133 54 54 22 43 0 3330999 = 4603314 := by decide +kernel
theorem projectionRank133_182_54_54_22 : triRankFastB 133 182 54 54 22 = 4603314 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 70 + 113 by decide, triRankChunk_add, Nat.zero_add, projectionRank133_182_54_54_22_0]
  rw [show 113 = 70 + 43 by decide, triRankChunk_add, Nat.zero_add, projectionRank133_182_54_54_22_1]
  exact projectionRank133_182_54_54_22_2
private def cML_projectionUG182_54_54_22_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 528, 549, 569, 588, 606, 623, 639, 654, 668, 681, 693, 704, 714, 723, 731, 738, 744, 749, 753, 756, 758]
private def rIL_projectionUG182_54_54_22_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747]
private theorem cMF_projectionUG182_54_54_22_2 : cFastB 54 54 22 236 54 54 = 759 := by decide +kernel
private theorem root_projectionUG182_54_54_22_2 : Nat.sqrt 759 = 27 := by decide +kernel
private theorem cm_projectionUG182_54_54_22_2 : buildCMid 54 54 22 236 (nmin (182 + 1) 54) 0 = cML_projectionUG182_54_54_22_2 := by decide +kernel
private theorem rl_projectionUG182_54_54_22_2 : buildRInf 2 759 200 1 = rIL_projectionUG182_54_54_22_2 := by decide +kernel
private theorem projectionUG182_54_54_22_2_0 : pluckerChunk 182 54 54 22 236 2 27 cML_projectionUG182_54_54_22_2 rIL_projectionUG182_54_54_22_2 759 26 264 0 0 = (291977, 1410359) := by decide +kernel
private theorem projectionUG182_54_54_22_2_1 : pluckerChunk 182 54 54 22 236 2 27 cML_projectionUG182_54_54_22_2 rIL_projectionUG182_54_54_22_2 759 26 238 291977 1410359 = (1996411, 14092095) := by decide +kernel
private theorem projectionUG182_54_54_22_2_2 : pluckerChunk 182 54 54 22 236 2 27 cML_projectionUG182_54_54_22_2 rIL_projectionUG182_54_54_22_2 759 26 212 1996411 14092095 = (4772397, 55513757) := by decide +kernel
private theorem projectionUG182_54_54_22_2_3 : pluckerChunk 182 54 54 22 236 2 27 cML_projectionUG182_54_54_22_2 rIL_projectionUG182_54_54_22_2 759 26 186 4772397 55513757 = (7158321, 138127150) := by decide +kernel
private theorem projectionUG182_54_54_22_2_4 : pluckerChunk 182 54 54 22 236 2 27 cML_projectionUG182_54_54_22_2 rIL_projectionUG182_54_54_22_2 759 26 160 7158321 138127150 = (9039954, 250889943) := by decide +kernel
private theorem projectionUG182_54_54_22_2_5 : pluckerChunk 182 54 54 22 236 2 27 cML_projectionUG182_54_54_22_2 rIL_projectionUG182_54_54_22_2 759 26 134 9039954 250889943 = (10408503, 368116364) := by decide +kernel
private theorem projectionUG182_54_54_22_2_6 : pluckerChunk 182 54 54 22 236 2 27 cML_projectionUG182_54_54_22_2 rIL_projectionUG182_54_54_22_2 759 26 108 10408503 368116364 = (11263969, 463126171) := by decide +kernel
private theorem projectionUG182_54_54_22_2_7 : pluckerChunk 182 54 54 22 236 2 27 cML_projectionUG182_54_54_22_2 rIL_projectionUG182_54_54_22_2 759 26 82 11263969 463126171 = (11627215, 512338745) := by decide +kernel
private theorem projectionUG182_54_54_22_2_8 : pluckerChunk 182 54 54 22 236 2 27 cML_projectionUG182_54_54_22_2 rIL_projectionUG182_54_54_22_2 759 26 56 11627215 512338745 = (11674053, 519730340) := by decide +kernel
private theorem projectionUG182_54_54_22_2_9 : pluckerChunk 182 54 54 22 236 2 27 cML_projectionUG182_54_54_22_2 rIL_projectionUG182_54_54_22_2 759 26 30 11674053 519730340 = (11674053, 519730340) := by decide +kernel
private theorem projectionUG182_54_54_22_2_10 : pluckerChunk 182 54 54 22 236 2 27 cML_projectionUG182_54_54_22_2 rIL_projectionUG182_54_54_22_2 759 26 4 11674053 519730340 = (11674053, 519730340) := by decide +kernel
private theorem projectionUG182_54_54_22_2_11 : pluckerChunk 182 54 54 22 236 2 27 cML_projectionUG182_54_54_22_2 rIL_projectionUG182_54_54_22_2 759 4 0 11674053 519730340 = (11674053, 519730340) := by decide +kernel
theorem projectionUG182_54_54_22_2 : pluckerUGFast 182 54 54 22 236 2 = (11674053, 519730340) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG182_54_54_22_2 root_projectionUG182_54_54_22_2 cm_projectionUG182_54_54_22_2 rl_projectionUG182_54_54_22_2
  rw [show 54 + 236 = 26 + 264 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_2_0]
  rw [show 264 = 26 + 238 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_2_1]
  rw [show 238 = 26 + 212 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_2_2]
  rw [show 212 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_2_3]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_2_4]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_2_5]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_2_6]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_2_7]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_2_8]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_2_9]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_2_10]
  exact projectionUG182_54_54_22_2_11
private def cML_projectionUG182_54_54_22_54 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 528, 549, 569, 588, 606, 623, 639, 654, 668, 681, 693, 704, 714, 723, 731, 738, 744, 749, 753, 756, 758]
private def rIL_projectionUG182_54_54_22_54 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721]
private theorem cMF_projectionUG182_54_54_22_54 : cFastB 54 54 22 236 54 54 = 759 := by decide +kernel
private theorem root_projectionUG182_54_54_22_54 : Nat.sqrt 759 = 27 := by decide +kernel
private theorem cm_projectionUG182_54_54_22_54 : buildCMid 54 54 22 236 (nmin (182 + 1) 54) 0 = cML_projectionUG182_54_54_22_54 := by decide +kernel
private theorem rl_projectionUG182_54_54_22_54 : buildRInf 54 759 200 1 = rIL_projectionUG182_54_54_22_54 := by decide +kernel
private theorem projectionUG182_54_54_22_54_0 : pluckerChunk 182 54 54 22 236 54 27 cML_projectionUG182_54_54_22_54 rIL_projectionUG182_54_54_22_54 759 26 264 0 0 = (202069, 11485151) := by decide +kernel
private theorem projectionUG182_54_54_22_54_1 : pluckerChunk 182 54 54 22 236 54 27 cML_projectionUG182_54_54_22_54 rIL_projectionUG182_54_54_22_54 759 26 238 202069 11485151 = (1334858, 78899259) := by decide +kernel
private theorem projectionUG182_54_54_22_54_2 : pluckerChunk 182 54 54 22 236 54 27 cML_projectionUG182_54_54_22_54 rIL_projectionUG182_54_54_22_54 759 26 212 1334858 78899259 = (2989576, 197570095) := by decide +kernel
private theorem projectionUG182_54_54_22_54_3 : pluckerChunk 182 54 54 22 236 54 27 cML_projectionUG182_54_54_22_54 rIL_projectionUG182_54_54_22_54 759 26 186 2989576 197570095 = (4138139, 309557646) := by decide +kernel
private theorem projectionUG182_54_54_22_54_4 : pluckerChunk 182 54 54 22 236 54 27 cML_projectionUG182_54_54_22_54 rIL_projectionUG182_54_54_22_54 759 26 160 4138139 309557646 = (4773619, 387888860) := by decide +kernel
private theorem projectionUG182_54_54_22_54_5 : pluckerChunk 182 54 54 22 236 54 27 cML_projectionUG182_54_54_22_54 rIL_projectionUG182_54_54_22_54 759 26 134 4773619 387888860 = (4934429, 411682085) := by decide +kernel
private theorem projectionUG182_54_54_22_54_6 : pluckerChunk 182 54 54 22 236 54 27 cML_projectionUG182_54_54_22_54 rIL_projectionUG182_54_54_22_54 759 26 108 4934429 411682085 = (4934839, 411753956) := by decide +kernel
private theorem projectionUG182_54_54_22_54_7 : pluckerChunk 182 54 54 22 236 54 27 cML_projectionUG182_54_54_22_54 rIL_projectionUG182_54_54_22_54 759 26 82 4934839 411753956 = (4934839, 411753956) := by decide +kernel
private theorem projectionUG182_54_54_22_54_8 : pluckerChunk 182 54 54 22 236 54 27 cML_projectionUG182_54_54_22_54 rIL_projectionUG182_54_54_22_54 759 26 56 4934839 411753956 = (4934839, 411753956) := by decide +kernel
private theorem projectionUG182_54_54_22_54_9 : pluckerChunk 182 54 54 22 236 54 27 cML_projectionUG182_54_54_22_54 rIL_projectionUG182_54_54_22_54 759 26 30 4934839 411753956 = (4934839, 411753956) := by decide +kernel
private theorem projectionUG182_54_54_22_54_10 : pluckerChunk 182 54 54 22 236 54 27 cML_projectionUG182_54_54_22_54 rIL_projectionUG182_54_54_22_54 759 26 4 4934839 411753956 = (4934839, 411753956) := by decide +kernel
private theorem projectionUG182_54_54_22_54_11 : pluckerChunk 182 54 54 22 236 54 27 cML_projectionUG182_54_54_22_54 rIL_projectionUG182_54_54_22_54 759 4 0 4934839 411753956 = (4934839, 411753956) := by decide +kernel
theorem projectionUG182_54_54_22_54 : pluckerUGFast 182 54 54 22 236 54 = (4934839, 411753956) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG182_54_54_22_54 root_projectionUG182_54_54_22_54 cm_projectionUG182_54_54_22_54 rl_projectionUG182_54_54_22_54
  rw [show 54 + 236 = 26 + 264 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_54_0]
  rw [show 264 = 26 + 238 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_54_1]
  rw [show 238 = 26 + 212 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_54_2]
  rw [show 212 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_54_3]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_54_4]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_54_5]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_54_6]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_54_7]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_54_8]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_54_9]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_54_10]
  exact projectionUG182_54_54_22_54_11
private def cML_projectionUG182_54_54_22_76 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 528, 549, 569, 588, 606, 623, 639, 654, 668, 681, 693, 704, 714, 723, 731, 738, 744, 749, 753, 756, 758]
private def rIL_projectionUG182_54_54_22_76 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721]
private theorem cMF_projectionUG182_54_54_22_76 : cFastB 54 54 22 236 54 54 = 759 := by decide +kernel
private theorem root_projectionUG182_54_54_22_76 : Nat.sqrt 759 = 27 := by decide +kernel
private theorem cm_projectionUG182_54_54_22_76 : buildCMid 54 54 22 236 (nmin (182 + 1) 54) 0 = cML_projectionUG182_54_54_22_76 := by decide +kernel
private theorem rl_projectionUG182_54_54_22_76 : buildRInf 76 759 200 1 = rIL_projectionUG182_54_54_22_76 := by decide +kernel
private theorem projectionUG182_54_54_22_76_0 : pluckerChunk 182 54 54 22 236 76 27 cML_projectionUG182_54_54_22_76 rIL_projectionUG182_54_54_22_76 759 26 264 0 0 = (164031, 12932751) := by decide +kernel
private theorem projectionUG182_54_54_22_76_1 : pluckerChunk 182 54 54 22 236 76 27 cML_projectionUG182_54_54_22_76 rIL_projectionUG182_54_54_22_76 759 26 238 164031 12932751 = (1055040, 85600525) := by decide +kernel
private theorem projectionUG182_54_54_22_76_2 : pluckerChunk 182 54 54 22 236 76 27 cML_projectionUG182_54_54_22_76 rIL_projectionUG182_54_54_22_76 759 26 212 1055040 85600525 = (2277128, 200047031) := by decide +kernel
private theorem projectionUG182_54_54_22_76_3 : pluckerChunk 182 54 54 22 236 76 27 cML_projectionUG182_54_54_22_76 rIL_projectionUG182_54_54_22_76 759 26 186 2277128 200047031 = (2991543, 285292989) := by decide +kernel
private theorem projectionUG182_54_54_22_76_4 : pluckerChunk 182 54 54 22 236 76 27 cML_projectionUG182_54_54_22_76 rIL_projectionUG182_54_54_22_76 759 26 160 2991543 285292989 = (3213610, 317351540) := by decide +kernel
private theorem projectionUG182_54_54_22_76_5 : pluckerChunk 182 54 54 22 236 76 27 cML_projectionUG182_54_54_22_76 rIL_projectionUG182_54_54_22_76 759 26 134 3213610 317351540 = (3217134, 317949487) := by decide +kernel
private theorem projectionUG182_54_54_22_76_6 : pluckerChunk 182 54 54 22 236 76 27 cML_projectionUG182_54_54_22_76 rIL_projectionUG182_54_54_22_76 759 26 108 3217134 317949487 = (3217134, 317949487) := by decide +kernel
private theorem projectionUG182_54_54_22_76_7 : pluckerChunk 182 54 54 22 236 76 27 cML_projectionUG182_54_54_22_76 rIL_projectionUG182_54_54_22_76 759 26 82 3217134 317949487 = (3217134, 317949487) := by decide +kernel
private theorem projectionUG182_54_54_22_76_8 : pluckerChunk 182 54 54 22 236 76 27 cML_projectionUG182_54_54_22_76 rIL_projectionUG182_54_54_22_76 759 26 56 3217134 317949487 = (3217134, 317949487) := by decide +kernel
private theorem projectionUG182_54_54_22_76_9 : pluckerChunk 182 54 54 22 236 76 27 cML_projectionUG182_54_54_22_76 rIL_projectionUG182_54_54_22_76 759 26 30 3217134 317949487 = (3217134, 317949487) := by decide +kernel
private theorem projectionUG182_54_54_22_76_10 : pluckerChunk 182 54 54 22 236 76 27 cML_projectionUG182_54_54_22_76 rIL_projectionUG182_54_54_22_76 759 26 4 3217134 317949487 = (3217134, 317949487) := by decide +kernel
private theorem projectionUG182_54_54_22_76_11 : pluckerChunk 182 54 54 22 236 76 27 cML_projectionUG182_54_54_22_76 rIL_projectionUG182_54_54_22_76 759 4 0 3217134 317949487 = (3217134, 317949487) := by decide +kernel
theorem projectionUG182_54_54_22_76 : pluckerUGFast 182 54 54 22 236 76 = (3217134, 317949487) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG182_54_54_22_76 root_projectionUG182_54_54_22_76 cm_projectionUG182_54_54_22_76 rl_projectionUG182_54_54_22_76
  rw [show 54 + 236 = 26 + 264 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_76_0]
  rw [show 264 = 26 + 238 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_76_1]
  rw [show 238 = 26 + 212 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_76_2]
  rw [show 212 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_76_3]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_76_4]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_76_5]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_76_6]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_76_7]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_76_8]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_76_9]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, projectionUG182_54_54_22_76_10]
  exact projectionUG182_54_54_22_76_11
theorem projectionStats185_55_55_22 : triStatsFast 185 55 55 22 = (123947, 13114531, 4341480) := by decide +kernel

private theorem projectionRank135_185_55_55_22_0 : triRankChunk 135 55 55 22 70 116 0 = 386559 := by decide +kernel
private theorem projectionRank135_185_55_55_22_1 : triRankChunk 135 55 55 22 70 46 386559 = 3382425 := by decide +kernel
private theorem projectionRank135_185_55_55_22_2 : triRankChunk 135 55 55 22 46 0 3382425 = 4880234 := by decide +kernel
theorem projectionRank135_185_55_55_22 : triRankFastB 135 185 55 55 22 = 4880234 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 70 + 116 by decide, triRankChunk_add, Nat.zero_add, projectionRank135_185_55_55_22_0]
  rw [show 116 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, projectionRank135_185_55_55_22_1]
  exact projectionRank135_185_55_55_22_2
private def cML_projectionUG185_55_55_22_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 551, 572, 592, 611, 629, 646, 662, 677, 691, 704, 716, 727, 737, 746, 754, 761, 767, 772, 776, 779, 781]
private def rIL_projectionUG185_55_55_22_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775]
private theorem cMF_projectionUG185_55_55_22_2 : cFastB 55 55 22 240 55 55 = 782 := by decide +kernel
private theorem root_projectionUG185_55_55_22_2 : Nat.sqrt 782 = 27 := by decide +kernel
private theorem cm_projectionUG185_55_55_22_2 : buildCMid 55 55 22 240 (nmin (185 + 1) 55) 0 = cML_projectionUG185_55_55_22_2 := by decide +kernel
private theorem rl_projectionUG185_55_55_22_2 : buildRInf 2 782 200 1 = rIL_projectionUG185_55_55_22_2 := by decide +kernel
private theorem projectionUG185_55_55_22_2_0 : pluckerChunk 185 55 55 22 240 2 27 cML_projectionUG185_55_55_22_2 rIL_projectionUG185_55_55_22_2 782 26 269 0 0 = (297164, 1435328) := by decide +kernel
private theorem projectionUG185_55_55_22_2_1 : pluckerChunk 185 55 55 22 240 2 27 cML_projectionUG185_55_55_22_2 rIL_projectionUG185_55_55_22_2 782 26 243 297164 1435328 = (2034568, 14358747) := by decide +kernel
private theorem projectionUG185_55_55_22_2_2 : pluckerChunk 185 55 55 22 240 2 27 cML_projectionUG185_55_55_22_2 rIL_projectionUG185_55_55_22_2 782 26 217 2034568 14358747 = (4944667, 56726040) := by decide +kernel
private theorem projectionUG185_55_55_22_2_3 : pluckerChunk 185 55 55 22 240 2 27 cML_projectionUG185_55_55_22_2 rIL_projectionUG185_55_55_22_2 782 26 191 4944667 56726040 = (7472326, 142031120) := by decide +kernel
private theorem projectionUG185_55_55_22_2_4 : pluckerChunk 185 55 55 22 240 2 27 cML_projectionUG185_55_55_22_2 rIL_projectionUG185_55_55_22_2 782 26 165 7472326 142031120 = (9483010, 260488953) := by decide +kernel
private theorem projectionUG185_55_55_22_2_5 : pluckerChunk 185 55 55 22 240 2 27 cML_projectionUG185_55_55_22_2 rIL_projectionUG185_55_55_22_2 782 26 139 9483010 260488953 = (10965062, 385969750) := by decide +kernel
private theorem projectionUG185_55_55_22_2_6 : pluckerChunk 185 55 55 22 240 2 27 cML_projectionUG185_55_55_22_2 rIL_projectionUG185_55_55_22_2 782 26 113 10965062 385969750 = (11918482, 490984647) := by decide +kernel
private theorem projectionUG185_55_55_22_2_7 : pluckerChunk 185 55 55 22 240 2 27 cML_projectionUG185_55_55_22_2 rIL_projectionUG185_55_55_22_2 782 26 87 11918482 490984647 = (12357058, 550088290) := by decide +kernel
private theorem projectionUG185_55_55_22_2_8 : pluckerChunk 185 55 55 22 240 2 27 cML_projectionUG185_55_55_22_2 rIL_projectionUG185_55_55_22_2 782 26 61 12357058 550088290 = (12431951, 561888371) := by decide +kernel
private theorem projectionUG185_55_55_22_2_9 : pluckerChunk 185 55 55 22 240 2 27 cML_projectionUG185_55_55_22_2 rIL_projectionUG185_55_55_22_2 782 26 35 12431951 561888371 = (12431951, 561888371) := by decide +kernel
private theorem projectionUG185_55_55_22_2_10 : pluckerChunk 185 55 55 22 240 2 27 cML_projectionUG185_55_55_22_2 rIL_projectionUG185_55_55_22_2 782 26 9 12431951 561888371 = (12431951, 561888371) := by decide +kernel
private theorem projectionUG185_55_55_22_2_11 : pluckerChunk 185 55 55 22 240 2 27 cML_projectionUG185_55_55_22_2 rIL_projectionUG185_55_55_22_2 782 9 0 12431951 561888371 = (12431951, 561888371) := by decide +kernel
theorem projectionUG185_55_55_22_2 : pluckerUGFast 185 55 55 22 240 2 = (12431951, 561888371) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG185_55_55_22_2 root_projectionUG185_55_55_22_2 cm_projectionUG185_55_55_22_2 rl_projectionUG185_55_55_22_2
  rw [show 55 + 240 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_2_0]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_2_1]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_2_2]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_2_3]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_2_4]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_2_5]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_2_6]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_2_7]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_2_8]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_2_9]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_2_10]
  exact projectionUG185_55_55_22_2_11
private def cML_projectionUG185_55_55_22_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 551, 572, 592, 611, 629, 646, 662, 677, 691, 704, 716, 727, 737, 746, 754, 761, 767, 772, 776, 779, 781]
private def rIL_projectionUG185_55_55_22_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757]
private theorem cMF_projectionUG185_55_55_22_7 : cFastB 55 55 22 240 55 55 = 782 := by decide +kernel
private theorem root_projectionUG185_55_55_22_7 : Nat.sqrt 782 = 27 := by decide +kernel
private theorem cm_projectionUG185_55_55_22_7 : buildCMid 55 55 22 240 (nmin (185 + 1) 55) 0 = cML_projectionUG185_55_55_22_7 := by decide +kernel
private theorem rl_projectionUG185_55_55_22_7 : buildRInf 7 782 200 1 = rIL_projectionUG185_55_55_22_7 := by decide +kernel
private theorem projectionUG185_55_55_22_7_0 : pluckerChunk 185 55 55 22 240 7 27 cML_projectionUG185_55_55_22_7 rIL_projectionUG185_55_55_22_7 782 26 269 0 0 = (288519, 2836308) := by decide +kernel
private theorem projectionUG185_55_55_22_7_1 : pluckerChunk 185 55 55 22 240 7 27 cML_projectionUG185_55_55_22_7 rIL_projectionUG185_55_55_22_7 782 26 243 288519 2836308 = (1970815, 23792109) := by decide +kernel
private theorem projectionUG185_55_55_22_7_2 : pluckerChunk 185 55 55 22 240 7 27 cML_projectionUG185_55_55_22_7 rIL_projectionUG185_55_55_22_7 782 26 217 1970815 23792109 = (4741812, 82981662) := by decide +kernel
private theorem projectionUG185_55_55_22_7_3 : pluckerChunk 185 55 55 22 240 7 27 cML_projectionUG185_55_55_22_7 rIL_projectionUG185_55_55_22_7 782 26 191 4741812 82981662 = (7060872, 185085830) := by decide +kernel
private theorem projectionUG185_55_55_22_7_4 : pluckerChunk 185 55 55 22 240 7 27 cML_projectionUG185_55_55_22_7 rIL_projectionUG185_55_55_22_7 782 26 165 7060872 185085830 = (8852480, 310187911) := by decide +kernel
private theorem projectionUG185_55_55_22_7_5 : pluckerChunk 185 55 55 22 240 7 27 cML_projectionUG185_55_55_22_7 rIL_projectionUG185_55_55_22_7 782 26 139 8852480 310187911 = (10115456, 430921004) := by decide +kernel
private theorem projectionUG185_55_55_22_7_6 : pluckerChunk 185 55 55 22 240 7 27 cML_projectionUG185_55_55_22_7 rIL_projectionUG185_55_55_22_7 782 26 113 10115456 430921004 = (10849816, 519798384) := by decide +kernel
private theorem projectionUG185_55_55_22_7_7 : pluckerChunk 185 55 55 22 240 7 27 cML_projectionUG185_55_55_22_7 rIL_projectionUG185_55_55_22_7 782 26 87 10849816 519798384 = (11095511, 555527202) := by decide +kernel
private theorem projectionUG185_55_55_22_7_8 : pluckerChunk 185 55 55 22 240 7 27 cML_projectionUG185_55_55_22_7 rIL_projectionUG185_55_55_22_7 782 26 61 11095511 555527202 = (11107761, 557586196) := by decide +kernel
private theorem projectionUG185_55_55_22_7_9 : pluckerChunk 185 55 55 22 240 7 27 cML_projectionUG185_55_55_22_7 rIL_projectionUG185_55_55_22_7 782 26 35 11107761 557586196 = (11107761, 557586196) := by decide +kernel
private theorem projectionUG185_55_55_22_7_10 : pluckerChunk 185 55 55 22 240 7 27 cML_projectionUG185_55_55_22_7 rIL_projectionUG185_55_55_22_7 782 26 9 11107761 557586196 = (11107761, 557586196) := by decide +kernel
private theorem projectionUG185_55_55_22_7_11 : pluckerChunk 185 55 55 22 240 7 27 cML_projectionUG185_55_55_22_7 rIL_projectionUG185_55_55_22_7 782 9 0 11107761 557586196 = (11107761, 557586196) := by decide +kernel
theorem projectionUG185_55_55_22_7 : pluckerUGFast 185 55 55 22 240 7 = (11107761, 557586196) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG185_55_55_22_7 root_projectionUG185_55_55_22_7 cm_projectionUG185_55_55_22_7 rl_projectionUG185_55_55_22_7
  rw [show 55 + 240 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_7_0]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_7_1]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_7_2]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_7_3]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_7_4]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_7_5]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_7_6]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_7_7]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_7_8]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_7_9]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_7_10]
  exact projectionUG185_55_55_22_7_11
private def cML_projectionUG185_55_55_22_18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 551, 572, 592, 611, 629, 646, 662, 677, 691, 704, 716, 727, 737, 746, 754, 761, 767, 772, 776, 779, 781]
private def rIL_projectionUG185_55_55_22_18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747]
private theorem cMF_projectionUG185_55_55_22_18 : cFastB 55 55 22 240 55 55 = 782 := by decide +kernel
private theorem root_projectionUG185_55_55_22_18 : Nat.sqrt 782 = 27 := by decide +kernel
private theorem cm_projectionUG185_55_55_22_18 : buildCMid 55 55 22 240 (nmin (185 + 1) 55) 0 = cML_projectionUG185_55_55_22_18 := by decide +kernel
private theorem rl_projectionUG185_55_55_22_18 : buildRInf 18 782 200 1 = rIL_projectionUG185_55_55_22_18 := by decide +kernel
private theorem projectionUG185_55_55_22_18_0 : pluckerChunk 185 55 55 22 240 18 27 cML_projectionUG185_55_55_22_18 rIL_projectionUG185_55_55_22_18 782 26 269 0 0 = (269500, 5614160) := by decide +kernel
private theorem projectionUG185_55_55_22_18_1 : pluckerChunk 185 55 55 22 240 18 27 cML_projectionUG185_55_55_22_18 rIL_projectionUG185_55_55_22_18 782 26 243 269500 5614160 = (1830899, 42253938) := by decide +kernel
private theorem projectionUG185_55_55_22_18_2 : pluckerChunk 185 55 55 22 240 18 27 cML_projectionUG185_55_55_22_18 rIL_projectionUG185_55_55_22_18 782 26 217 1830899 42253938 = (4333162, 128798580) := by decide +kernel
private theorem projectionUG185_55_55_22_18_3 : pluckerChunk 185 55 55 22 240 18 27 cML_projectionUG185_55_55_22_18 rIL_projectionUG185_55_55_22_18 782 26 191 4333162 128798580 = (6330560, 248737711) := by decide +kernel
private theorem projectionUG185_55_55_22_18_4 : pluckerChunk 185 55 55 22 240 18 27 cML_projectionUG185_55_55_22_18 rIL_projectionUG185_55_55_22_18 782 26 165 6330560 248737711 = (7799326, 375008934) := by decide +kernel
private theorem projectionUG185_55_55_22_18_5 : pluckerChunk 185 55 55 22 240 18 27 cML_projectionUG185_55_55_22_18 rIL_projectionUG185_55_55_22_18 782 26 139 7799326 375008934 = (8739460, 480123385) := by decide +kernel
private theorem projectionUG185_55_55_22_18_6 : pluckerChunk 185 55 55 22 240 18 27 cML_projectionUG185_55_55_22_18 rIL_projectionUG185_55_55_22_18 782 26 113 8739460 480123385 = (9154126, 537033121) := by decide +kernel
private theorem projectionUG185_55_55_22_18_7 : pluckerChunk 185 55 55 22 240 18 27 cML_projectionUG185_55_55_22_18 rIL_projectionUG185_55_55_22_18 782 26 87 9154126 537033121 = (9198511, 544178595) := by decide +kernel
private theorem projectionUG185_55_55_22_18_8 : pluckerChunk 185 55 55 22 240 18 27 cML_projectionUG185_55_55_22_18 rIL_projectionUG185_55_55_22_18 782 26 61 9198511 544178595 = (9198511, 544178595) := by decide +kernel
private theorem projectionUG185_55_55_22_18_9 : pluckerChunk 185 55 55 22 240 18 27 cML_projectionUG185_55_55_22_18 rIL_projectionUG185_55_55_22_18 782 26 35 9198511 544178595 = (9198511, 544178595) := by decide +kernel
private theorem projectionUG185_55_55_22_18_10 : pluckerChunk 185 55 55 22 240 18 27 cML_projectionUG185_55_55_22_18 rIL_projectionUG185_55_55_22_18 782 26 9 9198511 544178595 = (9198511, 544178595) := by decide +kernel
private theorem projectionUG185_55_55_22_18_11 : pluckerChunk 185 55 55 22 240 18 27 cML_projectionUG185_55_55_22_18 rIL_projectionUG185_55_55_22_18 782 9 0 9198511 544178595 = (9198511, 544178595) := by decide +kernel
theorem projectionUG185_55_55_22_18 : pluckerUGFast 185 55 55 22 240 18 = (9198511, 544178595) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG185_55_55_22_18 root_projectionUG185_55_55_22_18 cm_projectionUG185_55_55_22_18 rl_projectionUG185_55_55_22_18
  rw [show 55 + 240 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_18_0]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_18_1]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_18_2]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_18_3]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_18_4]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_18_5]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_18_6]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_18_7]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_18_8]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_18_9]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_18_10]
  exact projectionUG185_55_55_22_18_11
private def cML_projectionUG185_55_55_22_32 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 551, 572, 592, 611, 629, 646, 662, 677, 691, 704, 716, 727, 737, 746, 754, 761, 767, 772, 776, 779, 781]
private def rIL_projectionUG185_55_55_22_32 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768]
private theorem cMF_projectionUG185_55_55_22_32 : cFastB 55 55 22 240 55 55 = 782 := by decide +kernel
private theorem root_projectionUG185_55_55_22_32 : Nat.sqrt 782 = 27 := by decide +kernel
private theorem cm_projectionUG185_55_55_22_32 : buildCMid 55 55 22 240 (nmin (185 + 1) 55) 0 = cML_projectionUG185_55_55_22_32 := by decide +kernel
private theorem rl_projectionUG185_55_55_22_32 : buildRInf 32 782 200 1 = rIL_projectionUG185_55_55_22_32 := by decide +kernel
private theorem projectionUG185_55_55_22_32_0 : pluckerChunk 185 55 55 22 240 32 27 cML_projectionUG185_55_55_22_32 rIL_projectionUG185_55_55_22_32 782 26 269 0 0 = (245294, 8544458) := by decide +kernel
private theorem projectionUG185_55_55_22_32_1 : pluckerChunk 185 55 55 22 240 32 27 cML_projectionUG185_55_55_22_32 rIL_projectionUG185_55_55_22_32 782 26 243 245294 8544458 = (1652833, 61297858) := by decide +kernel
private theorem projectionUG185_55_55_22_32_2 : pluckerChunk 185 55 55 22 240 32 27 cML_projectionUG185_55_55_22_32 rIL_projectionUG185_55_55_22_32 782 26 217 1652833 61297858 = (3862011, 169749078) := by decide +kernel
private theorem projectionUG185_55_55_22_32_3 : pluckerChunk 185 55 55 22 240 32 27 cML_projectionUG185_55_55_22_32 rIL_projectionUG185_55_55_22_32 782 26 191 3862011 169749078 = (5560201, 296763225) := by decide +kernel
private theorem projectionUG185_55_55_22_32_4 : pluckerChunk 185 55 55 22 240 32 27 cML_projectionUG185_55_55_22_32 rIL_projectionUG185_55_55_22_32 782 26 165 5560201 296763225 = (6729759, 414550648) := by decide +kernel
private theorem projectionUG185_55_55_22_32_5 : pluckerChunk 185 55 55 22 240 32 27 cML_projectionUG185_55_55_22_32 rIL_projectionUG185_55_55_22_32 782 26 139 6729759 414550648 = (7370690, 495622391) := by decide +kernel
private theorem projectionUG185_55_55_22_32_6 : pluckerChunk 185 55 55 22 240 32 27 cML_projectionUG185_55_55_22_32 rIL_projectionUG185_55_55_22_32 782 26 113 7370690 495622391 = (7527184, 519288540) := by decide +kernel
private theorem projectionUG185_55_55_22_32_7 : pluckerChunk 185 55 55 22 240 32 27 cML_projectionUG185_55_55_22_32 rIL_projectionUG185_55_55_22_32 782 26 87 7527184 519288540 = (7527455, 519337078) := by decide +kernel
private theorem projectionUG185_55_55_22_32_8 : pluckerChunk 185 55 55 22 240 32 27 cML_projectionUG185_55_55_22_32 rIL_projectionUG185_55_55_22_32 782 26 61 7527455 519337078 = (7527455, 519337078) := by decide +kernel
private theorem projectionUG185_55_55_22_32_9 : pluckerChunk 185 55 55 22 240 32 27 cML_projectionUG185_55_55_22_32 rIL_projectionUG185_55_55_22_32 782 26 35 7527455 519337078 = (7527455, 519337078) := by decide +kernel
private theorem projectionUG185_55_55_22_32_10 : pluckerChunk 185 55 55 22 240 32 27 cML_projectionUG185_55_55_22_32 rIL_projectionUG185_55_55_22_32 782 26 9 7527455 519337078 = (7527455, 519337078) := by decide +kernel
private theorem projectionUG185_55_55_22_32_11 : pluckerChunk 185 55 55 22 240 32 27 cML_projectionUG185_55_55_22_32 rIL_projectionUG185_55_55_22_32 782 9 0 7527455 519337078 = (7527455, 519337078) := by decide +kernel
theorem projectionUG185_55_55_22_32 : pluckerUGFast 185 55 55 22 240 32 = (7527455, 519337078) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG185_55_55_22_32 root_projectionUG185_55_55_22_32 cm_projectionUG185_55_55_22_32 rl_projectionUG185_55_55_22_32
  rw [show 55 + 240 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_32_0]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_32_1]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_32_2]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_32_3]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_32_4]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_32_5]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_32_6]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_32_7]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_32_8]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_32_9]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_32_10]
  exact projectionUG185_55_55_22_32_11
private def cML_projectionUG185_55_55_22_33 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 551, 572, 592, 611, 629, 646, 662, 677, 691, 704, 716, 727, 737, 746, 754, 761, 767, 772, 776, 779, 781]
private def rIL_projectionUG185_55_55_22_33 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768]
private theorem cMF_projectionUG185_55_55_22_33 : cFastB 55 55 22 240 55 55 = 782 := by decide +kernel
private theorem root_projectionUG185_55_55_22_33 : Nat.sqrt 782 = 27 := by decide +kernel
private theorem cm_projectionUG185_55_55_22_33 : buildCMid 55 55 22 240 (nmin (185 + 1) 55) 0 = cML_projectionUG185_55_55_22_33 := by decide +kernel
private theorem rl_projectionUG185_55_55_22_33 : buildRInf 33 782 200 1 = rIL_projectionUG185_55_55_22_33 := by decide +kernel
private theorem projectionUG185_55_55_22_33_0 : pluckerChunk 185 55 55 22 240 33 27 cML_projectionUG185_55_55_22_33 rIL_projectionUG185_55_55_22_33 782 26 269 0 0 = (243565, 8727830) := by decide +kernel
private theorem projectionUG185_55_55_22_33_1 : pluckerChunk 185 55 55 22 240 33 27 cML_projectionUG185_55_55_22_33 rIL_projectionUG185_55_55_22_33 782 26 243 243565 8727830 = (1640114, 62467353) := by decide +kernel
private theorem projectionUG185_55_55_22_33_2 : pluckerChunk 185 55 55 22 240 33 27 cML_projectionUG185_55_55_22_33 rIL_projectionUG185_55_55_22_33 782 26 217 1640114 62467353 = (3829098, 172113801) := by decide +kernel
private theorem projectionUG185_55_55_22_33_3 : pluckerChunk 185 55 55 22 240 33 27 cML_projectionUG185_55_55_22_33 rIL_projectionUG185_55_55_22_33 782 26 191 3829098 172113801 = (5506956, 299281374) := by decide +kernel
private theorem projectionUG185_55_55_22_33_4 : pluckerChunk 185 55 55 22 240 33 27 cML_projectionUG185_55_55_22_33 rIL_projectionUG185_55_55_22_33 782 26 165 5506956 299281374 = (6656182, 416164959) := by decide +kernel
private theorem projectionUG185_55_55_22_33_5 : pluckerChunk 185 55 55 22 240 33 27 cML_projectionUG185_55_55_22_33 rIL_projectionUG185_55_55_22_33 782 26 139 6656182 416164959 = (7276792, 495276661) := by decide +kernel
private theorem projectionUG185_55_55_22_33_6 : pluckerChunk 185 55 55 22 240 33 27 cML_projectionUG185_55_55_22_33 rIL_projectionUG185_55_55_22_33 782 26 113 7276792 495276661 = (7419363, 516962279) := by decide +kernel
private theorem projectionUG185_55_55_22_33_7 : pluckerChunk 185 55 55 22 240 33 27 cML_projectionUG185_55_55_22_33 rIL_projectionUG185_55_55_22_33 782 26 87 7419363 516962279 = (7419452, 516978379) := by decide +kernel
private theorem projectionUG185_55_55_22_33_8 : pluckerChunk 185 55 55 22 240 33 27 cML_projectionUG185_55_55_22_33 rIL_projectionUG185_55_55_22_33 782 26 61 7419452 516978379 = (7419452, 516978379) := by decide +kernel
private theorem projectionUG185_55_55_22_33_9 : pluckerChunk 185 55 55 22 240 33 27 cML_projectionUG185_55_55_22_33 rIL_projectionUG185_55_55_22_33 782 26 35 7419452 516978379 = (7419452, 516978379) := by decide +kernel
private theorem projectionUG185_55_55_22_33_10 : pluckerChunk 185 55 55 22 240 33 27 cML_projectionUG185_55_55_22_33 rIL_projectionUG185_55_55_22_33 782 26 9 7419452 516978379 = (7419452, 516978379) := by decide +kernel
private theorem projectionUG185_55_55_22_33_11 : pluckerChunk 185 55 55 22 240 33 27 cML_projectionUG185_55_55_22_33 rIL_projectionUG185_55_55_22_33 782 9 0 7419452 516978379 = (7419452, 516978379) := by decide +kernel
theorem projectionUG185_55_55_22_33 : pluckerUGFast 185 55 55 22 240 33 = (7419452, 516978379) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG185_55_55_22_33 root_projectionUG185_55_55_22_33 cm_projectionUG185_55_55_22_33 rl_projectionUG185_55_55_22_33
  rw [show 55 + 240 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_33_0]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_33_1]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_33_2]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_33_3]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_33_4]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_33_5]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_33_6]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_33_7]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_33_8]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_33_9]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_33_10]
  exact projectionUG185_55_55_22_33_11
private def cML_projectionUG185_55_55_22_35 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 551, 572, 592, 611, 629, 646, 662, 677, 691, 704, 716, 727, 737, 746, 754, 761, 767, 772, 776, 779, 781]
private def rIL_projectionUG185_55_55_22_35 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768]
private theorem cMF_projectionUG185_55_55_22_35 : cFastB 55 55 22 240 55 55 = 782 := by decide +kernel
private theorem root_projectionUG185_55_55_22_35 : Nat.sqrt 782 = 27 := by decide +kernel
private theorem cm_projectionUG185_55_55_22_35 : buildCMid 55 55 22 240 (nmin (185 + 1) 55) 0 = cML_projectionUG185_55_55_22_35 := by decide +kernel
private theorem rl_projectionUG185_55_55_22_35 : buildRInf 35 782 200 1 = rIL_projectionUG185_55_55_22_35 := by decide +kernel
private theorem projectionUG185_55_55_22_35_0 : pluckerChunk 185 55 55 22 240 35 27 cML_projectionUG185_55_55_22_35 rIL_projectionUG185_55_55_22_35 782 26 269 0 0 = (240107, 9084200) := by decide +kernel
private theorem projectionUG185_55_55_22_35_1 : pluckerChunk 185 55 55 22 240 35 27 cML_projectionUG185_55_55_22_35 rIL_projectionUG185_55_55_22_35 782 26 243 240107 9084200 = (1614676, 64730029) := by decide +kernel
private theorem projectionUG185_55_55_22_35_2 : pluckerChunk 185 55 55 22 240 35 27 cML_projectionUG185_55_55_22_35 rIL_projectionUG185_55_55_22_35 782 26 217 1614676 64730029 = (3763272, 176645769) := by decide +kernel
private theorem projectionUG185_55_55_22_35_3 : pluckerChunk 185 55 55 22 240 35 27 cML_projectionUG185_55_55_22_35 rIL_projectionUG185_55_55_22_35 782 26 191 3763272 176645769 = (5400466, 303998202) := by decide +kernel
private theorem projectionUG185_55_55_22_35_4 : pluckerChunk 185 55 55 22 240 35 27 cML_projectionUG185_55_55_22_35 rIL_projectionUG185_55_55_22_35 782 26 165 5400466 303998202 = (6509028, 418952119) := by decide +kernel
private theorem projectionUG185_55_55_22_35_5 : pluckerChunk 185 55 55 22 240 35 27 cML_projectionUG185_55_55_22_35 rIL_projectionUG185_55_55_22_35 782 26 139 6509028 418952119 = (7089039, 494027236) := by decide +kernel
private theorem projectionUG185_55_55_22_35_6 : pluckerChunk 185 55 55 22 240 35 27 cML_projectionUG185_55_55_22_35 rIL_projectionUG185_55_55_22_35 782 26 113 7089039 494027236 = (7205792, 511988714) := by decide +kernel
private theorem projectionUG185_55_55_22_35_7 : pluckerChunk 185 55 55 22 240 35 27 cML_projectionUG185_55_55_22_35 rIL_projectionUG185_55_55_22_35 782 26 87 7205792 511988714 = (7205792, 511988714) := by decide +kernel
private theorem projectionUG185_55_55_22_35_8 : pluckerChunk 185 55 55 22 240 35 27 cML_projectionUG185_55_55_22_35 rIL_projectionUG185_55_55_22_35 782 26 61 7205792 511988714 = (7205792, 511988714) := by decide +kernel
private theorem projectionUG185_55_55_22_35_9 : pluckerChunk 185 55 55 22 240 35 27 cML_projectionUG185_55_55_22_35 rIL_projectionUG185_55_55_22_35 782 26 35 7205792 511988714 = (7205792, 511988714) := by decide +kernel
private theorem projectionUG185_55_55_22_35_10 : pluckerChunk 185 55 55 22 240 35 27 cML_projectionUG185_55_55_22_35 rIL_projectionUG185_55_55_22_35 782 26 9 7205792 511988714 = (7205792, 511988714) := by decide +kernel
private theorem projectionUG185_55_55_22_35_11 : pluckerChunk 185 55 55 22 240 35 27 cML_projectionUG185_55_55_22_35 rIL_projectionUG185_55_55_22_35 782 9 0 7205792 511988714 = (7205792, 511988714) := by decide +kernel
theorem projectionUG185_55_55_22_35 : pluckerUGFast 185 55 55 22 240 35 = (7205792, 511988714) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG185_55_55_22_35 root_projectionUG185_55_55_22_35 cm_projectionUG185_55_55_22_35 rl_projectionUG185_55_55_22_35
  rw [show 55 + 240 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_35_0]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_35_1]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_35_2]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_35_3]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_35_4]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_35_5]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_35_6]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_35_7]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_35_8]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_35_9]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, projectionUG185_55_55_22_35_10]
  exact projectionUG185_55_55_22_35_11
theorem projectionStats188_60_60_26 : triStatsFast 188 60 60 26 = (150255, 16300935, 5786361) := by decide +kernel

private theorem projectionRank138_188_60_60_26_0 : triRankChunk 138 60 60 26 70 119 0 = 512631 := by decide +kernel
private theorem projectionRank138_188_60_60_26_1 : triRankChunk 138 60 60 26 70 49 512631 = 4137629 := by decide +kernel
private theorem projectionRank138_188_60_60_26_2 : triRankChunk 138 60 60 26 49 0 4137629 = 6016773 := by decide +kernel
theorem projectionRank138_188_60_60_26 : triRankFastB 138 188 60 60 26 = 6016773 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 70 + 119 by decide, triRankChunk_add, Nat.zero_add, projectionRank138_188_60_60_26_0]
  rw [show 119 = 70 + 49 by decide, triRankChunk_add, Nat.zero_add, projectionRank138_188_60_60_26_1]
  exact projectionRank138_188_60_60_26_2
private def cML_projectionUG188_60_60_26_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 620, 645, 669, 692, 714, 735, 755, 774, 792, 809, 825, 840, 854, 867, 879, 890, 900, 909, 917, 924, 930, 935, 939, 942, 944]
private def rIL_projectionUG188_60_60_26_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943]
private theorem cMF_projectionUG188_60_60_26_3 : cFastB 60 60 26 248 60 60 = 945 := by decide +kernel
private theorem root_projectionUG188_60_60_26_3 : Nat.sqrt 945 = 30 := by decide +kernel
private theorem cm_projectionUG188_60_60_26_3 : buildCMid 60 60 26 248 (nmin (188 + 1) 60) 0 = cML_projectionUG188_60_60_26_3 := by decide +kernel
private theorem rl_projectionUG188_60_60_26_3 : buildRInf 3 945 200 1 = rIL_projectionUG188_60_60_26_3 := by decide +kernel
private theorem projectionUG188_60_60_26_3_0 : pluckerChunk 188 60 60 26 248 3 30 cML_projectionUG188_60_60_26_3 rIL_projectionUG188_60_60_26_3 945 26 282 0 0 = (300622, 1752596) := by decide +kernel
private theorem projectionUG188_60_60_26_3_1 : pluckerChunk 188 60 60 26 248 3 30 cML_projectionUG188_60_60_26_3 rIL_projectionUG188_60_60_26_3 945 26 256 300622 1752596 = (2065554, 16603269) := by decide +kernel
private theorem projectionUG188_60_60_26_3_2 : pluckerChunk 188 60 60 26 248 3 30 cML_projectionUG188_60_60_26_3 rIL_projectionUG188_60_60_26_3 945 26 230 2065554 16603269 = (5509412, 64130299) := by decide +kernel
private theorem projectionUG188_60_60_26_3_3 : pluckerChunk 188 60 60 26 248 3 30 cML_projectionUG188_60_60_26_3 rIL_projectionUG188_60_60_26_3 945 26 204 5509412 64130299 = (8649370, 161039856) := by decide +kernel
private theorem projectionUG188_60_60_26_3_4 : pluckerChunk 188 60 60 26 248 3 30 cML_projectionUG188_60_60_26_3 rIL_projectionUG188_60_60_26_3 945 26 178 8649370 161039856 = (11181414, 300940884) := by decide +kernel
private theorem projectionUG188_60_60_26_3_5 : pluckerChunk 188 60 60 26 248 3 30 cML_projectionUG188_60_60_26_3 rIL_projectionUG188_60_60_26_3 945 26 152 11181414 300940884 = (13074773, 454321670) := by decide +kernel
private theorem projectionUG188_60_60_26_3_6 : pluckerChunk 188 60 60 26 248 3 30 cML_projectionUG188_60_60_26_3 rIL_projectionUG188_60_60_26_3 945 26 126 13074773 454321670 = (14329312, 587975424) := by decide +kernel
private theorem projectionUG188_60_60_26_3_7 : pluckerChunk 188 60 60 26 248 3 30 cML_projectionUG188_60_60_26_3 rIL_projectionUG188_60_60_26_3 945 26 100 14329312 587975424 = (14956536, 670353014) := by decide +kernel
private theorem projectionUG188_60_60_26_3_8 : pluckerChunk 188 60 60 26 248 3 30 cML_projectionUG188_60_60_26_3 rIL_projectionUG188_60_60_26_3 945 26 74 14956536 670353014 = (15103865, 693175853) := by decide +kernel
private theorem projectionUG188_60_60_26_3_9 : pluckerChunk 188 60 60 26 248 3 30 cML_projectionUG188_60_60_26_3 rIL_projectionUG188_60_60_26_3 945 26 48 15103865 693175853 = (15104968, 693373618) := by decide +kernel
private theorem projectionUG188_60_60_26_3_10 : pluckerChunk 188 60 60 26 248 3 30 cML_projectionUG188_60_60_26_3 rIL_projectionUG188_60_60_26_3 945 26 22 15104968 693373618 = (15104968, 693373618) := by decide +kernel
private theorem projectionUG188_60_60_26_3_11 : pluckerChunk 188 60 60 26 248 3 30 cML_projectionUG188_60_60_26_3 rIL_projectionUG188_60_60_26_3 945 22 0 15104968 693373618 = (15104968, 693373618) := by decide +kernel
theorem projectionUG188_60_60_26_3 : pluckerUGFast 188 60 60 26 248 3 = (15104968, 693373618) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG188_60_60_26_3 root_projectionUG188_60_60_26_3 cm_projectionUG188_60_60_26_3 rl_projectionUG188_60_60_26_3
  rw [show 60 + 248 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, projectionUG188_60_60_26_3_0]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, projectionUG188_60_60_26_3_1]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, projectionUG188_60_60_26_3_2]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, projectionUG188_60_60_26_3_3]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, projectionUG188_60_60_26_3_4]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, projectionUG188_60_60_26_3_5]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, projectionUG188_60_60_26_3_6]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, projectionUG188_60_60_26_3_7]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, projectionUG188_60_60_26_3_8]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, projectionUG188_60_60_26_3_9]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, projectionUG188_60_60_26_3_10]
  exact projectionUG188_60_60_26_3_11
private def cML_projectionUG188_60_60_26_54 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 620, 645, 669, 692, 714, 735, 755, 774, 792, 809, 825, 840, 854, 867, 879, 890, 900, 909, 917, 924, 930, 935, 939, 942, 944]
private def rIL_projectionUG188_60_60_26_54 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_projectionUG188_60_60_26_54 : cFastB 60 60 26 248 60 60 = 945 := by decide +kernel
private theorem root_projectionUG188_60_60_26_54 : Nat.sqrt 945 = 30 := by decide +kernel
private theorem cm_projectionUG188_60_60_26_54 : buildCMid 60 60 26 248 (nmin (188 + 1) 60) 0 = cML_projectionUG188_60_60_26_54 := by decide +kernel
private theorem rl_projectionUG188_60_60_26_54 : buildRInf 54 945 200 1 = rIL_projectionUG188_60_60_26_54 := by decide +kernel
private theorem projectionUG188_60_60_26_54_0 : pluckerChunk 188 60 60 26 248 54 30 cML_projectionUG188_60_60_26_54 rIL_projectionUG188_60_60_26_54 945 26 282 0 0 = (212443, 12074537) := by decide +kernel
private theorem projectionUG188_60_60_26_54_1 : pluckerChunk 188 60 60 26 248 54 30 cML_projectionUG188_60_60_26_54 rIL_projectionUG188_60_60_26_54 945 26 256 212443 12074537 = (1415151, 83592483) := by decide +kernel
private theorem projectionUG188_60_60_26_54_2 : pluckerChunk 188 60 60 26 248 54 30 cML_projectionUG188_60_60_26_54 rIL_projectionUG188_60_60_26_54 945 26 230 1415151 83592483 = (3583618, 230470193) := by decide +kernel
private theorem projectionUG188_60_60_26_54_3 : pluckerChunk 188 60 60 26 248 54 30 cML_projectionUG188_60_60_26_54 rIL_projectionUG188_60_60_26_54 945 26 204 3583618 230470193 = (5221501, 381461501) := by decide +kernel
private theorem projectionUG188_60_60_26_54_4 : pluckerChunk 188 60 60 26 248 54 30 cML_projectionUG188_60_60_26_54 rIL_projectionUG188_60_60_26_54 945 26 178 5221501 381461501 = (6220564, 499441024) := by decide +kernel
private theorem projectionUG188_60_60_26_54_5 : pluckerChunk 188 60 60 26 248 54 30 cML_projectionUG188_60_60_26_54 rIL_projectionUG188_60_60_26_54 945 26 152 6220564 499441024 = (6595448, 553300153) := by decide +kernel
private theorem projectionUG188_60_60_26_54_6 : pluckerChunk 188 60 60 26 248 54 30 cML_projectionUG188_60_60_26_54 rIL_projectionUG188_60_60_26_54 945 26 126 6595448 553300153 = (6615160, 556619604) := by decide +kernel
private theorem projectionUG188_60_60_26_54_7 : pluckerChunk 188 60 60 26 248 54 30 cML_projectionUG188_60_60_26_54 rIL_projectionUG188_60_60_26_54 945 26 100 6615160 556619604 = (6615160, 556619604) := by decide +kernel
private theorem projectionUG188_60_60_26_54_8 : pluckerChunk 188 60 60 26 248 54 30 cML_projectionUG188_60_60_26_54 rIL_projectionUG188_60_60_26_54 945 26 74 6615160 556619604 = (6615160, 556619604) := by decide +kernel
private theorem projectionUG188_60_60_26_54_9 : pluckerChunk 188 60 60 26 248 54 30 cML_projectionUG188_60_60_26_54 rIL_projectionUG188_60_60_26_54 945 26 48 6615160 556619604 = (6615160, 556619604) := by decide +kernel
private theorem projectionUG188_60_60_26_54_10 : pluckerChunk 188 60 60 26 248 54 30 cML_projectionUG188_60_60_26_54 rIL_projectionUG188_60_60_26_54 945 26 22 6615160 556619604 = (6615160, 556619604) := by decide +kernel
private theorem projectionUG188_60_60_26_54_11 : pluckerChunk 188 60 60 26 248 54 30 cML_projectionUG188_60_60_26_54 rIL_projectionUG188_60_60_26_54 945 22 0 6615160 556619604 = (6615160, 556619604) := by decide +kernel
theorem projectionUG188_60_60_26_54 : pluckerUGFast 188 60 60 26 248 54 = (6615160, 556619604) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG188_60_60_26_54 root_projectionUG188_60_60_26_54 cm_projectionUG188_60_60_26_54 rl_projectionUG188_60_60_26_54
  rw [show 60 + 248 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, projectionUG188_60_60_26_54_0]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, projectionUG188_60_60_26_54_1]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, projectionUG188_60_60_26_54_2]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, projectionUG188_60_60_26_54_3]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, projectionUG188_60_60_26_54_4]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, projectionUG188_60_60_26_54_5]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, projectionUG188_60_60_26_54_6]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, projectionUG188_60_60_26_54_7]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, projectionUG188_60_60_26_54_8]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, projectionUG188_60_60_26_54_9]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, projectionUG188_60_60_26_54_10]
  exact projectionUG188_60_60_26_54_11
theorem projectionStats191_59_59_26 : triStatsFast 191 59 59 26 = (149175, 16374519, 5663538) := by decide +kernel

private theorem projectionRank140_191_59_59_26_0 : triRankChunk 140 59 59 26 70 122 0 = 467568 := by decide +kernel
private theorem projectionRank140_191_59_59_26_1 : triRankChunk 140 59 59 26 70 52 467568 = 3942774 := by decide +kernel
private theorem projectionRank140_191_59_59_26_2 : triRankChunk 140 59 59 26 52 0 3942774 = 6082401 := by decide +kernel
theorem projectionRank140_191_59_59_26 : triRankFastB 140 191 59 59 26 = 6082401 := by
  apply triRankFastB_of_chunk
  rw [show 191 + 1 = 70 + 122 by decide, triRankChunk_add, Nat.zero_add, projectionRank140_191_59_59_26_0]
  rw [show 122 = 70 + 52 by decide, triRankChunk_add, Nat.zero_add, projectionRank140_191_59_59_26_1]
  exact projectionRank140_191_59_59_26_2
private def cML_projectionUG191_59_59_26_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_projectionUG191_59_59_26_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908]
private theorem cMF_projectionUG191_59_59_26_7 : cFastB 59 59 26 250 59 59 = 918 := by decide +kernel
private theorem root_projectionUG191_59_59_26_7 : Nat.sqrt 918 = 30 := by decide +kernel
private theorem cm_projectionUG191_59_59_26_7 : buildCMid 59 59 26 250 (nmin (191 + 1) 59) 0 = cML_projectionUG191_59_59_26_7 := by decide +kernel
private theorem rl_projectionUG191_59_59_26_7 : buildRInf 7 918 200 1 = rIL_projectionUG191_59_59_26_7 := by decide +kernel
private theorem projectionUG191_59_59_26_7_0 : pluckerChunk 191 59 59 26 250 7 30 cML_projectionUG191_59_59_26_7 rIL_projectionUG191_59_59_26_7 918 26 283 0 0 = (298893, 2938116) := by decide +kernel
private theorem projectionUG191_59_59_26_7_1 : pluckerChunk 191 59 59 26 250 7 30 cML_projectionUG191_59_59_26_7 rIL_projectionUG191_59_59_26_7 918 26 257 298893 2938116 = (2052801, 24712836) := by decide +kernel
private theorem projectionUG191_59_59_26_7_2 : pluckerChunk 191 59 59 26 250 7 30 cML_projectionUG191_59_59_26_7 rIL_projectionUG191_59_59_26_7 918 26 231 2052801 24712836 = (5381714, 87966648) := by decide +kernel
private theorem projectionUG191_59_59_26_7_3 : pluckerChunk 191 59 59 26 250 7 30 cML_projectionUG191_59_59_26_7 rIL_projectionUG191_59_59_26_7 918 26 205 5381714 87966648 = (8308838, 203557092) := by decide +kernel
private theorem projectionUG191_59_59_26_7_4 : pluckerChunk 191 59 59 26 250 7 30 cML_projectionUG191_59_59_26_7 rIL_projectionUG191_59_59_26_7 918 26 179 8308838 203557092 = (10622448, 353957849) := by decide +kernel
private theorem projectionUG191_59_59_26_7_5 : pluckerChunk 191 59 59 26 250 7 30 cML_projectionUG191_59_59_26_7 rIL_projectionUG191_59_59_26_7 918 26 153 10622448 353957849 = (12315490, 507689258) := by decide +kernel
private theorem projectionUG191_59_59_26_7_6 : pluckerChunk 191 59 59 26 250 7 30 cML_projectionUG191_59_59_26_7 rIL_projectionUG191_59_59_26_7 918 26 127 12315490 507689258 = (13387964, 632481783) := by decide +kernel
private theorem projectionUG191_59_59_26_7_7 : pluckerChunk 191 59 59 26 250 7 30 cML_projectionUG191_59_59_26_7 rIL_projectionUG191_59_59_26_7 918 26 101 13387964 632481783 = (13857546, 698758547) := by decide +kernel
private theorem projectionUG191_59_59_26_7_8 : pluckerChunk 191 59 59 26 250 7 30 cML_projectionUG191_59_59_26_7 rIL_projectionUG191_59_59_26_7 918 26 75 13857546 698758547 = (13926060, 710008170) := by decide +kernel
private theorem projectionUG191_59_59_26_7_9 : pluckerChunk 191 59 59 26 250 7 30 cML_projectionUG191_59_59_26_7 rIL_projectionUG191_59_59_26_7 918 26 49 13926060 710008170 = (13926060, 710008170) := by decide +kernel
private theorem projectionUG191_59_59_26_7_10 : pluckerChunk 191 59 59 26 250 7 30 cML_projectionUG191_59_59_26_7 rIL_projectionUG191_59_59_26_7 918 26 23 13926060 710008170 = (13926060, 710008170) := by decide +kernel
private theorem projectionUG191_59_59_26_7_11 : pluckerChunk 191 59 59 26 250 7 30 cML_projectionUG191_59_59_26_7 rIL_projectionUG191_59_59_26_7 918 23 0 13926060 710008170 = (13926060, 710008170) := by decide +kernel
theorem projectionUG191_59_59_26_7 : pluckerUGFast 191 59 59 26 250 7 = (13926060, 710008170) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG191_59_59_26_7 root_projectionUG191_59_59_26_7 cm_projectionUG191_59_59_26_7 rl_projectionUG191_59_59_26_7
  rw [show 59 + 250 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_7_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_7_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_7_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_7_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_7_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_7_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_7_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_7_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_7_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_7_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_7_10]
  exact projectionUG191_59_59_26_7_11
private def cML_projectionUG191_59_59_26_19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_projectionUG191_59_59_26_19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836, 874, 912]
private theorem cMF_projectionUG191_59_59_26_19 : cFastB 59 59 26 250 59 59 = 918 := by decide +kernel
private theorem root_projectionUG191_59_59_26_19 : Nat.sqrt 918 = 30 := by decide +kernel
private theorem cm_projectionUG191_59_59_26_19 : buildCMid 59 59 26 250 (nmin (191 + 1) 59) 0 = cML_projectionUG191_59_59_26_19 := by decide +kernel
private theorem rl_projectionUG191_59_59_26_19 : buildRInf 19 918 200 1 = rIL_projectionUG191_59_59_26_19 := by decide +kernel
private theorem projectionUG191_59_59_26_19_0 : pluckerChunk 191 59 59 26 250 19 30 cML_projectionUG191_59_59_26_19 rIL_projectionUG191_59_59_26_19 918 26 283 0 0 = (278145, 6072240) := by decide +kernel
private theorem projectionUG191_59_59_26_19_1 : pluckerChunk 191 59 59 26 250 19 30 cML_projectionUG191_59_59_26_19 rIL_projectionUG191_59_59_26_19 918 26 257 278145 6072240 = (1899765, 45678228) := by decide +kernel
private theorem projectionUG191_59_59_26_19_2 : pluckerChunk 191 59 59 26 250 19 30 cML_projectionUG191_59_59_26_19 rIL_projectionUG191_59_59_26_19 918 26 231 1899765 45678228 = (4908913, 144265769) := by decide +kernel
private theorem projectionUG191_59_59_26_19_3 : pluckerChunk 191 59 59 26 250 19 30 cML_projectionUG191_59_59_26_19 rIL_projectionUG191_59_59_26_19 918 26 205 4908913 144265769 = (7419785, 287679208) := by decide +kernel
private theorem projectionUG191_59_59_26_19_4 : pluckerChunk 191 59 59 26 250 19 30 cML_projectionUG191_59_59_26_19 rIL_projectionUG191_59_59_26_19 918 26 179 7419785 287679208 = (9310089, 444680923) := by decide +kernel
private theorem projectionUG191_59_59_26_19_5 : pluckerChunk 191 59 59 26 250 19 30 cML_projectionUG191_59_59_26_19 rIL_projectionUG191_59_59_26_19 918 26 153 9310089 444680923 = (10579825, 583001378) := by decide +kernel
private theorem projectionUG191_59_59_26_19_6 : pluckerChunk 191 59 59 26 250 19 30 cML_projectionUG191_59_59_26_19 rIL_projectionUG191_59_59_26_19 918 26 127 10579825 583001378 = (11229618, 670454105) := by decide +kernel
private theorem projectionUG191_59_59_26_19_7 : pluckerChunk 191 59 59 26 250 19 30 cML_projectionUG191_59_59_26_19 rIL_projectionUG191_59_59_26_19 918 26 101 11229618 670454105 = (11359509, 691119732) := by decide +kernel
private theorem projectionUG191_59_59_26_19_8 : pluckerChunk 191 59 59 26 250 19 30 cML_projectionUG191_59_59_26_19 rIL_projectionUG191_59_59_26_19 918 26 75 11359509 691119732 = (11359565, 691130235) := by decide +kernel
private theorem projectionUG191_59_59_26_19_9 : pluckerChunk 191 59 59 26 250 19 30 cML_projectionUG191_59_59_26_19 rIL_projectionUG191_59_59_26_19 918 26 49 11359565 691130235 = (11359565, 691130235) := by decide +kernel
private theorem projectionUG191_59_59_26_19_10 : pluckerChunk 191 59 59 26 250 19 30 cML_projectionUG191_59_59_26_19 rIL_projectionUG191_59_59_26_19 918 26 23 11359565 691130235 = (11359565, 691130235) := by decide +kernel
private theorem projectionUG191_59_59_26_19_11 : pluckerChunk 191 59 59 26 250 19 30 cML_projectionUG191_59_59_26_19 rIL_projectionUG191_59_59_26_19 918 23 0 11359565 691130235 = (11359565, 691130235) := by decide +kernel
theorem projectionUG191_59_59_26_19 : pluckerUGFast 191 59 59 26 250 19 = (11359565, 691130235) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG191_59_59_26_19 root_projectionUG191_59_59_26_19 cm_projectionUG191_59_59_26_19 rl_projectionUG191_59_59_26_19
  rw [show 59 + 250 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_19_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_19_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_19_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_19_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_19_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_19_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_19_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_19_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_19_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_19_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_19_10]
  exact projectionUG191_59_59_26_19_11
private def cML_projectionUG191_59_59_26_24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_projectionUG191_59_59_26_24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740, 781, 822, 864, 906]
private theorem cMF_projectionUG191_59_59_26_24 : cFastB 59 59 26 250 59 59 = 918 := by decide +kernel
private theorem root_projectionUG191_59_59_26_24 : Nat.sqrt 918 = 30 := by decide +kernel
private theorem cm_projectionUG191_59_59_26_24 : buildCMid 59 59 26 250 (nmin (191 + 1) 59) 0 = cML_projectionUG191_59_59_26_24 := by decide +kernel
private theorem rl_projectionUG191_59_59_26_24 : buildRInf 24 918 200 1 = rIL_projectionUG191_59_59_26_24 := by decide +kernel
private theorem projectionUG191_59_59_26_24_0 : pluckerChunk 191 59 59 26 250 24 30 cML_projectionUG191_59_59_26_24 rIL_projectionUG191_59_59_26_24 918 26 283 0 0 = (269500, 7231160) := by decide +kernel
private theorem projectionUG191_59_59_26_24_1 : pluckerChunk 191 59 59 26 250 24 30 cML_projectionUG191_59_59_26_24 rIL_projectionUG191_59_59_26_24 918 26 257 269500 7231160 = (1836000, 53329803) := by decide +kernel
private theorem projectionUG191_59_59_26_24_2 : pluckerChunk 191 59 59 26 250 24 30 cML_projectionUG191_59_59_26_24 rIL_projectionUG191_59_59_26_24 918 26 231 1836000 53329803 = (4721930, 163249153) := by decide +kernel
private theorem projectionUG191_59_59_26_24_3 : pluckerChunk 191 59 59 26 250 24 30 cML_projectionUG191_59_59_26_24 rIL_projectionUG191_59_59_26_24 918 26 205 4721930 163249153 = (7098382, 312466000) := by decide +kernel
private theorem projectionUG191_59_59_26_24_4 : pluckerChunk 191 59 59 26 250 24 30 cML_projectionUG191_59_59_26_24 rIL_projectionUG191_59_59_26_24 918 26 179 7098382 312466000 = (8854266, 468281283) := by decide +kernel
private theorem projectionUG191_59_59_26_24_5 : pluckerChunk 191 59 59 26 250 24 30 cML_projectionUG191_59_59_26_24 rIL_projectionUG191_59_59_26_24 918 26 153 8854266 468281283 = (9989582, 598425466) := by decide +kernel
private theorem projectionUG191_59_59_26_24_6 : pluckerChunk 191 59 59 26 250 24 30 cML_projectionUG191_59_59_26_24 rIL_projectionUG191_59_59_26_24 918 26 127 9989582 598425466 = (10507494, 671072067) := by decide +kernel
private theorem projectionUG191_59_59_26_24_7 : pluckerChunk 191 59 59 26 250 24 30 cML_projectionUG191_59_59_26_24 rIL_projectionUG191_59_59_26_24 918 26 101 10507494 671072067 = (10571316, 681569676) := by decide +kernel
private theorem projectionUG191_59_59_26_24_8 : pluckerChunk 191 59 59 26 250 24 30 cML_projectionUG191_59_59_26_24 rIL_projectionUG191_59_59_26_24 918 26 75 10571316 681569676 = (10571316, 681569676) := by decide +kernel
private theorem projectionUG191_59_59_26_24_9 : pluckerChunk 191 59 59 26 250 24 30 cML_projectionUG191_59_59_26_24 rIL_projectionUG191_59_59_26_24 918 26 49 10571316 681569676 = (10571316, 681569676) := by decide +kernel
private theorem projectionUG191_59_59_26_24_10 : pluckerChunk 191 59 59 26 250 24 30 cML_projectionUG191_59_59_26_24 rIL_projectionUG191_59_59_26_24 918 26 23 10571316 681569676 = (10571316, 681569676) := by decide +kernel
private theorem projectionUG191_59_59_26_24_11 : pluckerChunk 191 59 59 26 250 24 30 cML_projectionUG191_59_59_26_24 rIL_projectionUG191_59_59_26_24 918 23 0 10571316 681569676 = (10571316, 681569676) := by decide +kernel
theorem projectionUG191_59_59_26_24 : pluckerUGFast 191 59 59 26 250 24 = (10571316, 681569676) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG191_59_59_26_24 root_projectionUG191_59_59_26_24 cm_projectionUG191_59_59_26_24 rl_projectionUG191_59_59_26_24
  rw [show 59 + 250 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_24_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_24_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_24_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_24_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_24_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_24_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_24_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_24_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_24_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_24_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_24_10]
  exact projectionUG191_59_59_26_24_11
private def cML_projectionUG191_59_59_26_25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_projectionUG191_59_59_26_25 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747, 789, 831, 874, 917]
private theorem cMF_projectionUG191_59_59_26_25 : cFastB 59 59 26 250 59 59 = 918 := by decide +kernel
private theorem root_projectionUG191_59_59_26_25 : Nat.sqrt 918 = 30 := by decide +kernel
private theorem cm_projectionUG191_59_59_26_25 : buildCMid 59 59 26 250 (nmin (191 + 1) 59) 0 = cML_projectionUG191_59_59_26_25 := by decide +kernel
private theorem rl_projectionUG191_59_59_26_25 : buildRInf 25 918 200 1 = rIL_projectionUG191_59_59_26_25 := by decide +kernel
private theorem projectionUG191_59_59_26_25_0 : pluckerChunk 191 59 59 26 250 25 30 cML_projectionUG191_59_59_26_25 rIL_projectionUG191_59_59_26_25 918 26 283 0 0 = (267771, 7452570) := by decide +kernel
private theorem projectionUG191_59_59_26_25_1 : pluckerChunk 191 59 59 26 250 25 30 cML_projectionUG191_59_59_26_25 rIL_projectionUG191_59_59_26_25 918 26 257 267771 7452570 = (1823247, 54783600) := by decide +kernel
private theorem projectionUG191_59_59_26_25_2 : pluckerChunk 191 59 59 26 250 25 30 cML_projectionUG191_59_59_26_25 rIL_projectionUG191_59_59_26_25 918 26 231 1823247 54783600 = (4685094, 166767232) := by decide +kernel
private theorem projectionUG191_59_59_26_25_3 : pluckerChunk 191 59 59 26 250 25 30 cML_projectionUG191_59_59_26_25 rIL_projectionUG191_59_59_26_25 918 26 205 4685094 166767232 = (7035962, 316909497) := by decide +kernel
private theorem projectionUG191_59_59_26_25_4 : pluckerChunk 191 59 59 26 250 25 30 cML_projectionUG191_59_59_26_25 rIL_projectionUG191_59_59_26_25 918 26 179 7035962 316909497 = (8766262, 472319830) := by decide +kernel
private theorem projectionUG191_59_59_26_25_5 : pluckerChunk 191 59 59 26 250 25 30 cML_projectionUG191_59_59_26_25 rIL_projectionUG191_59_59_26_25 918 26 153 8766262 472319830 = (9875994, 600728695) := by decide +kernel
private theorem projectionUG191_59_59_26_25_6 : pluckerChunk 191 59 59 26 250 25 30 cML_projectionUG191_59_59_26_25 rIL_projectionUG191_59_59_26_25 918 26 127 9875994 600728695 = (10369254, 670445508) := by decide +kernel
private theorem projectionUG191_59_59_26_25_7 : pluckerChunk 191 59 59 26 250 25 30 cML_projectionUG191_59_59_26_25 rIL_projectionUG191_59_59_26_25 918 26 101 10369254 670445508 = (10423639, 679448942) := by decide +kernel
private theorem projectionUG191_59_59_26_25_8 : pluckerChunk 191 59 59 26 250 25 30 cML_projectionUG191_59_59_26_25 rIL_projectionUG191_59_59_26_25 918 26 75 10423639 679448942 = (10423639, 679448942) := by decide +kernel
private theorem projectionUG191_59_59_26_25_9 : pluckerChunk 191 59 59 26 250 25 30 cML_projectionUG191_59_59_26_25 rIL_projectionUG191_59_59_26_25 918 26 49 10423639 679448942 = (10423639, 679448942) := by decide +kernel
private theorem projectionUG191_59_59_26_25_10 : pluckerChunk 191 59 59 26 250 25 30 cML_projectionUG191_59_59_26_25 rIL_projectionUG191_59_59_26_25 918 26 23 10423639 679448942 = (10423639, 679448942) := by decide +kernel
private theorem projectionUG191_59_59_26_25_11 : pluckerChunk 191 59 59 26 250 25 30 cML_projectionUG191_59_59_26_25 rIL_projectionUG191_59_59_26_25 918 23 0 10423639 679448942 = (10423639, 679448942) := by decide +kernel
theorem projectionUG191_59_59_26_25 : pluckerUGFast 191 59 59 26 250 25 = (10423639, 679448942) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG191_59_59_26_25 root_projectionUG191_59_59_26_25 cm_projectionUG191_59_59_26_25 rl_projectionUG191_59_59_26_25
  rw [show 59 + 250 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_25_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_25_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_25_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_25_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_25_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_25_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_25_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_25_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_25_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_25_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_25_10]
  exact projectionUG191_59_59_26_25_11
private def cML_projectionUG191_59_59_26_27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_projectionUG191_59_59_26_27 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 630, 672, 715, 758, 802, 846, 891]
private theorem cMF_projectionUG191_59_59_26_27 : cFastB 59 59 26 250 59 59 = 918 := by decide +kernel
private theorem root_projectionUG191_59_59_26_27 : Nat.sqrt 918 = 30 := by decide +kernel
private theorem cm_projectionUG191_59_59_26_27 : buildCMid 59 59 26 250 (nmin (191 + 1) 59) 0 = cML_projectionUG191_59_59_26_27 := by decide +kernel
private theorem rl_projectionUG191_59_59_26_27 : buildRInf 27 918 200 1 = rIL_projectionUG191_59_59_26_27 := by decide +kernel
private theorem projectionUG191_59_59_26_27_0 : pluckerChunk 191 59 59 26 250 27 30 cML_projectionUG191_59_59_26_27 rIL_projectionUG191_59_59_26_27 918 26 283 0 0 = (264313, 7885016) := by decide +kernel
private theorem projectionUG191_59_59_26_27_1 : pluckerChunk 191 59 59 26 250 27 30 cML_projectionUG191_59_59_26_27 rIL_projectionUG191_59_59_26_27 918 26 257 264313 7885016 = (1797741, 57614676) := by decide +kernel
private theorem projectionUG191_59_59_26_27_2 : pluckerChunk 191 59 59 26 250 27 30 cML_projectionUG191_59_59_26_27 rIL_projectionUG191_59_59_26_27 918 26 231 1797741 57614676 = (4612040, 173528201) := by decide +kernel
private theorem projectionUG191_59_59_26_27_3 : pluckerChunk 191 59 59 26 250 27 30 cML_projectionUG191_59_59_26_27 rIL_projectionUG191_59_59_26_27 918 26 205 4612040 173528201 = (6913040, 325305632) := by decide +kernel
private theorem projectionUG191_59_59_26_27_4 : pluckerChunk 191 59 59 26 250 27 30 cML_projectionUG191_59_59_26_27 rIL_projectionUG191_59_59_26_27 918 26 179 6913040 325305632 = (8593472, 479757995) := by decide +kernel
private theorem projectionUG191_59_59_26_27_5 : pluckerChunk 191 59 59 26 250 27 30 cML_projectionUG191_59_59_26_27 rIL_projectionUG191_59_59_26_27 918 26 153 8593472 479757995 = (9653336, 604615754) := by decide +kernel
private theorem projectionUG191_59_59_26_27_6 : pluckerChunk 191 59 59 26 250 27 30 cML_projectionUG191_59_59_26_27 rIL_projectionUG191_59_59_26_27 918 26 127 9653336 604615754 = (10099193, 668552921) := by decide +kernel
private theorem projectionUG191_59_59_26_27_7 : pluckerChunk 191 59 59 26 250 27 30 cML_projectionUG191_59_59_26_27 rIL_projectionUG191_59_59_26_27 918 26 101 10099193 668552921 = (10137998, 675059495) := by decide +kernel
private theorem projectionUG191_59_59_26_27_8 : pluckerChunk 191 59 59 26 250 27 30 cML_projectionUG191_59_59_26_27 rIL_projectionUG191_59_59_26_27 918 26 75 10137998 675059495 = (10137998, 675059495) := by decide +kernel
private theorem projectionUG191_59_59_26_27_9 : pluckerChunk 191 59 59 26 250 27 30 cML_projectionUG191_59_59_26_27 rIL_projectionUG191_59_59_26_27 918 26 49 10137998 675059495 = (10137998, 675059495) := by decide +kernel
private theorem projectionUG191_59_59_26_27_10 : pluckerChunk 191 59 59 26 250 27 30 cML_projectionUG191_59_59_26_27 rIL_projectionUG191_59_59_26_27 918 26 23 10137998 675059495 = (10137998, 675059495) := by decide +kernel
private theorem projectionUG191_59_59_26_27_11 : pluckerChunk 191 59 59 26 250 27 30 cML_projectionUG191_59_59_26_27 rIL_projectionUG191_59_59_26_27 918 23 0 10137998 675059495 = (10137998, 675059495) := by decide +kernel
theorem projectionUG191_59_59_26_27 : pluckerUGFast 191 59 59 26 250 27 = (10137998, 675059495) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG191_59_59_26_27 root_projectionUG191_59_59_26_27 cm_projectionUG191_59_59_26_27 rl_projectionUG191_59_59_26_27
  rw [show 59 + 250 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_27_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_27_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_27_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_27_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_27_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_27_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_27_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_27_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_27_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_27_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_27_10]
  exact projectionUG191_59_59_26_27_11
private def cML_projectionUG191_59_59_26_29 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_projectionUG191_59_59_26_29 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 720, 765, 811, 857, 904]
private theorem cMF_projectionUG191_59_59_26_29 : cFastB 59 59 26 250 59 59 = 918 := by decide +kernel
private theorem root_projectionUG191_59_59_26_29 : Nat.sqrt 918 = 30 := by decide +kernel
private theorem cm_projectionUG191_59_59_26_29 : buildCMid 59 59 26 250 (nmin (191 + 1) 59) 0 = cML_projectionUG191_59_59_26_29 := by decide +kernel
private theorem rl_projectionUG191_59_59_26_29 : buildRInf 29 918 200 1 = rIL_projectionUG191_59_59_26_29 := by decide +kernel
private theorem projectionUG191_59_59_26_29_0 : pluckerChunk 191 59 59 26 250 29 30 cML_projectionUG191_59_59_26_29 rIL_projectionUG191_59_59_26_29 918 26 283 0 0 = (260855, 8303630) := by decide +kernel
private theorem projectionUG191_59_59_26_29_1 : pluckerChunk 191 59 59 26 250 29 30 cML_projectionUG191_59_59_26_29 rIL_projectionUG191_59_59_26_29 918 26 257 260855 8303630 = (1772235, 60343728) := by decide +kernel
private theorem projectionUG191_59_59_26_29_2 : pluckerChunk 191 59 59 26 250 29 30 cML_projectionUG191_59_59_26_29 rIL_projectionUG191_59_59_26_29 918 26 231 1772235 60343728 = (4539494, 179953067) := by decide +kernel
private theorem projectionUG191_59_59_26_29_3 : pluckerChunk 191 59 59 26 250 29 30 cML_projectionUG191_59_59_26_29 rIL_projectionUG191_59_59_26_29 918 26 205 4539494 179953067 = (6791484, 333127972) := by decide +kernel
private theorem projectionUG191_59_59_26_29_4 : pluckerChunk 191 59 59 26 250 29 30 cML_projectionUG191_59_59_26_29 rIL_projectionUG191_59_59_26_29 918 26 179 6791484 333127972 = (8422906, 486429289) := by decide +kernel
private theorem projectionUG191_59_59_26_29_5 : pluckerChunk 191 59 59 26 250 29 30 cML_projectionUG191_59_59_26_29 rIL_projectionUG191_59_59_26_29 918 26 153 8422906 486429289 = (9433760, 607587482) := by decide +kernel
private theorem projectionUG191_59_59_26_29_6 : pluckerChunk 191 59 59 26 250 29 30 cML_projectionUG191_59_59_26_29 rIL_projectionUG191_59_59_26_29 918 26 127 9433760 607587482 = (9834046, 665794536) := by decide +kernel
private theorem projectionUG191_59_59_26_29_7 : pluckerChunk 191 59 59 26 250 29 30 cML_projectionUG191_59_59_26_29 rIL_projectionUG191_59_59_26_29 918 26 101 9834046 665794536 = (9860680, 670317856) := by decide +kernel
private theorem projectionUG191_59_59_26_29_8 : pluckerChunk 191 59 59 26 250 29 30 cML_projectionUG191_59_59_26_29 rIL_projectionUG191_59_59_26_29 918 26 75 9860680 670317856 = (9860680, 670317856) := by decide +kernel
private theorem projectionUG191_59_59_26_29_9 : pluckerChunk 191 59 59 26 250 29 30 cML_projectionUG191_59_59_26_29 rIL_projectionUG191_59_59_26_29 918 26 49 9860680 670317856 = (9860680, 670317856) := by decide +kernel
private theorem projectionUG191_59_59_26_29_10 : pluckerChunk 191 59 59 26 250 29 30 cML_projectionUG191_59_59_26_29 rIL_projectionUG191_59_59_26_29 918 26 23 9860680 670317856 = (9860680, 670317856) := by decide +kernel
private theorem projectionUG191_59_59_26_29_11 : pluckerChunk 191 59 59 26 250 29 30 cML_projectionUG191_59_59_26_29 rIL_projectionUG191_59_59_26_29 918 23 0 9860680 670317856 = (9860680, 670317856) := by decide +kernel
theorem projectionUG191_59_59_26_29 : pluckerUGFast 191 59 59 26 250 29 = (9860680, 670317856) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG191_59_59_26_29 root_projectionUG191_59_59_26_29 cm_projectionUG191_59_59_26_29 rl_projectionUG191_59_59_26_29
  rw [show 59 + 250 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_29_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_29_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_29_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_29_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_29_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_29_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_29_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_29_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_29_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_29_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_29_10]
  exact projectionUG191_59_59_26_29_11
private def cML_projectionUG191_59_59_26_30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_projectionUG191_59_59_26_30 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 767, 814, 861, 909]
private theorem cMF_projectionUG191_59_59_26_30 : cFastB 59 59 26 250 59 59 = 918 := by decide +kernel
private theorem root_projectionUG191_59_59_26_30 : Nat.sqrt 918 = 30 := by decide +kernel
private theorem cm_projectionUG191_59_59_26_30 : buildCMid 59 59 26 250 (nmin (191 + 1) 59) 0 = cML_projectionUG191_59_59_26_30 := by decide +kernel
private theorem rl_projectionUG191_59_59_26_30 : buildRInf 30 918 200 1 = rIL_projectionUG191_59_59_26_30 := by decide +kernel
private theorem projectionUG191_59_59_26_30_0 : pluckerChunk 191 59 59 26 250 30 30 cML_projectionUG191_59_59_26_30 rIL_projectionUG191_59_59_26_30 918 26 283 0 0 = (259126, 8507750) := by decide +kernel
private theorem projectionUG191_59_59_26_30_1 : pluckerChunk 191 59 59 26 250 30 30 cML_projectionUG191_59_59_26_30 rIL_projectionUG191_59_59_26_30 918 26 257 259126 8507750 = (1759482, 61669995) := by decide +kernel
private theorem projectionUG191_59_59_26_30_2 : pluckerChunk 191 59 59 26 250 30 30 cML_projectionUG191_59_59_26_30 rIL_projectionUG191_59_59_26_30 918 26 231 1759482 61669995 = (4503371, 183044186) := by decide +kernel
private theorem projectionUG191_59_59_26_30_3 : pluckerChunk 191 59 59 26 250 30 30 cML_projectionUG191_59_59_26_30 rIL_projectionUG191_59_59_26_30 918 26 205 4503371 183044186 = (6731103, 336834173) := by decide +kernel
private theorem projectionUG191_59_59_26_30_4 : pluckerChunk 191 59 59 26 250 30 30 cML_projectionUG191_59_59_26_30 rIL_projectionUG191_59_59_26_30 918 26 179 6731103 336834173 = (8338267, 489489156) := by decide +kernel
private theorem projectionUG191_59_59_26_30_5 : pluckerChunk 191 59 59 26 250 30 30 cML_projectionUG191_59_59_26_30 rIL_projectionUG191_59_59_26_30 918 26 153 8338267 489489156 = (9324863, 608739599) := by decide +kernel
private theorem projectionUG191_59_59_26_30_6 : pluckerChunk 191 59 59 26 250 30 30 cML_projectionUG191_59_59_26_30 rIL_projectionUG191_59_59_26_30 918 26 127 9324863 608739599 = (9703046, 664106146) := by decide +kernel
private theorem projectionUG191_59_59_26_30_7 : pluckerChunk 191 59 59 26 250 30 30 cML_projectionUG191_59_59_26_30 rIL_projectionUG191_59_59_26_30 918 26 101 9703046 664106146 = (9724717, 667810441) := by decide +kernel
private theorem projectionUG191_59_59_26_30_8 : pluckerChunk 191 59 59 26 250 30 30 cML_projectionUG191_59_59_26_30 rIL_projectionUG191_59_59_26_30 918 26 75 9724717 667810441 = (9724717, 667810441) := by decide +kernel
private theorem projectionUG191_59_59_26_30_9 : pluckerChunk 191 59 59 26 250 30 30 cML_projectionUG191_59_59_26_30 rIL_projectionUG191_59_59_26_30 918 26 49 9724717 667810441 = (9724717, 667810441) := by decide +kernel
private theorem projectionUG191_59_59_26_30_10 : pluckerChunk 191 59 59 26 250 30 30 cML_projectionUG191_59_59_26_30 rIL_projectionUG191_59_59_26_30 918 26 23 9724717 667810441 = (9724717, 667810441) := by decide +kernel
private theorem projectionUG191_59_59_26_30_11 : pluckerChunk 191 59 59 26 250 30 30 cML_projectionUG191_59_59_26_30 rIL_projectionUG191_59_59_26_30 918 23 0 9724717 667810441 = (9724717, 667810441) := by decide +kernel
theorem projectionUG191_59_59_26_30 : pluckerUGFast 191 59 59 26 250 30 = (9724717, 667810441) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG191_59_59_26_30 root_projectionUG191_59_59_26_30 cm_projectionUG191_59_59_26_30 rl_projectionUG191_59_59_26_30
  rw [show 59 + 250 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_30_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_30_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_30_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_30_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_30_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_30_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_30_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_30_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_30_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_30_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_30_10]
  exact projectionUG191_59_59_26_30_11
private def cML_projectionUG191_59_59_26_31 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_projectionUG191_59_59_26_31 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 816, 864, 913]
private theorem cMF_projectionUG191_59_59_26_31 : cFastB 59 59 26 250 59 59 = 918 := by decide +kernel
private theorem root_projectionUG191_59_59_26_31 : Nat.sqrt 918 = 30 := by decide +kernel
private theorem cm_projectionUG191_59_59_26_31 : buildCMid 59 59 26 250 (nmin (191 + 1) 59) 0 = cML_projectionUG191_59_59_26_31 := by decide +kernel
private theorem rl_projectionUG191_59_59_26_31 : buildRInf 31 918 200 1 = rIL_projectionUG191_59_59_26_31 := by decide +kernel
private theorem projectionUG191_59_59_26_31_0 : pluckerChunk 191 59 59 26 250 31 30 cML_projectionUG191_59_59_26_31 rIL_projectionUG191_59_59_26_31 918 26 283 0 0 = (257397, 8708412) := by decide +kernel
private theorem projectionUG191_59_59_26_31_1 : pluckerChunk 191 59 59 26 250 31 30 cML_projectionUG191_59_59_26_31 rIL_projectionUG191_59_59_26_31 918 26 257 257397 8708412 = (1746729, 62970756) := by decide +kernel
private theorem projectionUG191_59_59_26_31_2 : pluckerChunk 191 59 59 26 250 31 30 cML_projectionUG191_59_59_26_31 rIL_projectionUG191_59_59_26_31 918 26 231 1746729 62970756 = (4467329, 186056533) := by decide +kernel
private theorem projectionUG191_59_59_26_31_3 : pluckerChunk 191 59 59 26 250 31 30 cML_projectionUG191_59_59_26_31 rIL_projectionUG191_59_59_26_31 918 26 205 4467329 186056533 = (6670933, 340408146) := by decide +kernel
private theorem projectionUG191_59_59_26_31_4 : pluckerChunk 191 59 59 26 250 31 30 cML_projectionUG191_59_59_26_31 rIL_projectionUG191_59_59_26_31 918 26 179 6670933 340408146 = (8253969, 492370099) := by decide +kernel
private theorem projectionUG191_59_59_26_31_5 : pluckerChunk 191 59 59 26 250 31 30 cML_projectionUG191_59_59_26_31 rIL_projectionUG191_59_59_26_31 918 26 153 8253969 492370099 = (9216437, 609672855) := by decide +kernel
private theorem projectionUG191_59_59_26_31_6 : pluckerChunk 191 59 59 26 250 31 30 cML_projectionUG191_59_59_26_31 rIL_projectionUG191_59_59_26_31 918 26 127 9216437 609672855 = (9572978, 662219413) := by decide +kernel
private theorem projectionUG191_59_59_26_31_7 : pluckerChunk 191 59 59 26 250 31 30 cML_projectionUG191_59_59_26_31 rIL_projectionUG191_59_59_26_31 918 26 101 9572978 662219413 = (9590358, 665209662) := by decide +kernel
private theorem projectionUG191_59_59_26_31_8 : pluckerChunk 191 59 59 26 250 31 30 cML_projectionUG191_59_59_26_31 rIL_projectionUG191_59_59_26_31 918 26 75 9590358 665209662 = (9590358, 665209662) := by decide +kernel
private theorem projectionUG191_59_59_26_31_9 : pluckerChunk 191 59 59 26 250 31 30 cML_projectionUG191_59_59_26_31 rIL_projectionUG191_59_59_26_31 918 26 49 9590358 665209662 = (9590358, 665209662) := by decide +kernel
private theorem projectionUG191_59_59_26_31_10 : pluckerChunk 191 59 59 26 250 31 30 cML_projectionUG191_59_59_26_31 rIL_projectionUG191_59_59_26_31 918 26 23 9590358 665209662 = (9590358, 665209662) := by decide +kernel
private theorem projectionUG191_59_59_26_31_11 : pluckerChunk 191 59 59 26 250 31 30 cML_projectionUG191_59_59_26_31 rIL_projectionUG191_59_59_26_31 918 23 0 9590358 665209662 = (9590358, 665209662) := by decide +kernel
theorem projectionUG191_59_59_26_31 : pluckerUGFast 191 59 59 26 250 31 = (9590358, 665209662) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG191_59_59_26_31 root_projectionUG191_59_59_26_31 cm_projectionUG191_59_59_26_31 rl_projectionUG191_59_59_26_31
  rw [show 59 + 250 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_31_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_31_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_31_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_31_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_31_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_31_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_31_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_31_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_31_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_31_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG191_59_59_26_31_10]
  exact projectionUG191_59_59_26_31_11

end Koala7000.MiddleBanks
