import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows1
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refit40_64 : Device := ⟨⟨43,59,16,16,5,6,207⟩, 190, 0⟩
private theorem refit40_64_stats : triStatsFast 59 16 16 5 = (3744, 124890, 36424) := by decide +kernel
private theorem refit40_64_rank_0 : triRankChunk 43 16 16 5 60 0 0 = 48345 := by decide +kernel
private theorem refit40_64_rank : triRankFastB 43 59 16 16 5 = 48345 := by
  apply triRankFastB_of_chunk
  exact refit40_64_rank_0
private def cML_refit40_64_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 62, 66, 69, 71]
private def rIL_refit40_64_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69]
private theorem cMF_refit40_64_v : cFastB 16 16 5 75 16 16 = 72 := by decide +kernel
private theorem root_refit40_64_v : Nat.sqrt 72 = 8 := by decide +kernel
private theorem cm_refit40_64_v : buildCMid 16 16 5 75 (nmin (59 + 1) 16) 0 = cML_refit40_64_v := by decide +kernel
private theorem rl_refit40_64_v : buildRInf 6 72 200 1 = rIL_refit40_64_v := by decide +kernel
private theorem refit40_64_v_0 : pluckerChunk 59 16 16 5 75 6 8 cML_refit40_64_v rIL_refit40_64_v 72 26 65 0 0 = (47782, 532019) := by decide +kernel
private theorem refit40_64_v_1 : pluckerChunk 59 16 16 5 75 6 8 cML_refit40_64_v rIL_refit40_64_v 72 26 39 47782 532019 = (86366, 1646015) := by decide +kernel
private theorem refit40_64_v_2 : pluckerChunk 59 16 16 5 75 6 8 cML_refit40_64_v rIL_refit40_64_v 72 26 13 86366 1646015 = (88658, 1756827) := by decide +kernel
private theorem refit40_64_v_3 : pluckerChunk 59 16 16 5 75 6 8 cML_refit40_64_v rIL_refit40_64_v 72 13 0 88658 1756827 = (88658, 1756827) := by decide +kernel
private theorem refit40_64_v : pluckerUGFast 59 16 16 5 75 6 = (88658, 1756827) := by
  apply pluckerUGFast_of_chunk cMF_refit40_64_v root_refit40_64_v cm_refit40_64_v rl_refit40_64_v
  rw [show 16 + 75 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, refit40_64_v_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, refit40_64_v_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, refit40_64_v_2]
  exact refit40_64_v_3
private def cML_refit40_64_u : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 62, 66, 69, 71]
private def rIL_refit40_64_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_refit40_64_u : cFastB 16 16 5 75 16 16 = 72 := by decide +kernel
private theorem root_refit40_64_u : Nat.sqrt 72 = 8 := by decide +kernel
private theorem cm_refit40_64_u : buildCMid 16 16 5 75 (nmin (59 + 1) 16) 0 = cML_refit40_64_u := by decide +kernel
private theorem rl_refit40_64_u : buildRInf 0 72 200 1 = rIL_refit40_64_u := by decide +kernel
private theorem refit40_64_u_0 : pluckerChunk 59 16 16 5 75 0 8 cML_refit40_64_u rIL_refit40_64_u 72 26 65 0 0 = (56133, 228192) := by decide +kernel
private theorem refit40_64_u_1 : pluckerChunk 59 16 16 5 75 0 8 cML_refit40_64_u rIL_refit40_64_u 72 26 39 56133 228192 = (112886, 1353289) := by decide +kernel
private theorem refit40_64_u_2 : pluckerChunk 59 16 16 5 75 0 8 cML_refit40_64_u rIL_refit40_64_u 72 26 13 112886 1353289 = (124262, 1819264) := by decide +kernel
private theorem refit40_64_u_3 : pluckerChunk 59 16 16 5 75 0 8 cML_refit40_64_u rIL_refit40_64_u 72 13 0 124262 1819264 = (124262, 1819264) := by decide +kernel
private theorem refit40_64_u : pluckerUGFast 59 16 16 5 75 0 = (124262, 1819264) := by
  apply pluckerUGFast_of_chunk cMF_refit40_64_u root_refit40_64_u cm_refit40_64_u rl_refit40_64_u
  rw [show 16 + 75 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, refit40_64_u_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, refit40_64_u_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, refit40_64_u_2]
  exact refit40_64_u_3
theorem refit40_64_checked3101_3200 : proved 3101 3200 refit40_64 := by
  change skewCheck 3101 3200 190 0 ⟨43,59,16,16,5,6,207⟩ = true
  exact skewCheck_of_vals refit40_64_stats refit40_64_rank refit40_64_u refit40_64_v (by decide +kernel)

def refit40_65 : Device := ⟨⟨48,66,18,18,7,12,221⟩, 287, 0⟩
private theorem refit40_65_stats : triStatsFast 66 18 18 7 = (5568, 207976, 63080) := by decide +kernel
private theorem refit40_65_rank_0 : triRankChunk 48 18 18 7 67 0 0 = 79672 := by decide +kernel
private theorem refit40_65_rank : triRankFastB 48 66 18 18 7 = 79672 := by
  apply triRankFastB_of_chunk
  exact refit40_65_rank_0
private def cML_refit40_65_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_refit40_65_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91]
private theorem cMF_refit40_65_v : cFastB 18 18 7 84 18 18 = 96 := by decide +kernel
private theorem root_refit40_65_v : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_refit40_65_v : buildCMid 18 18 7 84 (nmin (66 + 1) 18) 0 = cML_refit40_65_v := by decide +kernel
private theorem rl_refit40_65_v : buildRInf 12 96 200 1 = rIL_refit40_65_v := by decide +kernel
private theorem refit40_65_v_0 : pluckerChunk 66 18 18 7 84 12 9 cML_refit40_65_v rIL_refit40_65_v 96 26 76 0 0 = (58832, 964722) := by decide +kernel
private theorem refit40_65_v_1 : pluckerChunk 66 18 18 7 84 12 9 cML_refit40_65_v rIL_refit40_65_v 96 26 50 58832 964722 = (115070, 2831314) := by decide +kernel
private theorem refit40_65_v_2 : pluckerChunk 66 18 18 7 84 12 9 cML_refit40_65_v rIL_refit40_65_v 96 26 24 115070 2831314 = (119768, 3080268) := by decide +kernel
private theorem refit40_65_v_3 : pluckerChunk 66 18 18 7 84 12 9 cML_refit40_65_v rIL_refit40_65_v 96 24 0 119768 3080268 = (119768, 3080268) := by decide +kernel
private theorem refit40_65_v : pluckerUGFast 66 18 18 7 84 12 = (119768, 3080268) := by
  apply pluckerUGFast_of_chunk cMF_refit40_65_v root_refit40_65_v cm_refit40_65_v rl_refit40_65_v
  rw [show 18 + 84 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, refit40_65_v_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, refit40_65_v_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, refit40_65_v_2]
  exact refit40_65_v_3
private def cML_refit40_65_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_refit40_65_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_refit40_65_u : cFastB 18 18 7 84 18 18 = 96 := by decide +kernel
private theorem root_refit40_65_u : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_refit40_65_u : buildCMid 18 18 7 84 (nmin (66 + 1) 18) 0 = cML_refit40_65_u := by decide +kernel
private theorem rl_refit40_65_u : buildRInf 0 96 200 1 = rIL_refit40_65_u := by decide +kernel
private theorem refit40_65_u_0 : pluckerChunk 66 18 18 7 84 0 9 cML_refit40_65_u rIL_refit40_65_u 96 26 76 0 0 = (76826, 268561) := by decide +kernel
private theorem refit40_65_u_1 : pluckerChunk 66 18 18 7 84 0 9 cML_refit40_65_u rIL_refit40_65_u 96 26 50 76826 268561 = (174115, 1980556) := by decide +kernel
private theorem refit40_65_u_2 : pluckerChunk 66 18 18 7 84 0 9 cML_refit40_65_u rIL_refit40_65_u 96 26 24 174115 1980556 = (207378, 3335220) := by decide +kernel
private theorem refit40_65_u_3 : pluckerChunk 66 18 18 7 84 0 9 cML_refit40_65_u rIL_refit40_65_u 96 24 0 207378 3335220 = (207808, 3360942) := by decide +kernel
private theorem refit40_65_u : pluckerUGFast 66 18 18 7 84 0 = (207808, 3360942) := by
  apply pluckerUGFast_of_chunk cMF_refit40_65_u root_refit40_65_u cm_refit40_65_u rl_refit40_65_u
  rw [show 18 + 84 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, refit40_65_u_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, refit40_65_u_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, refit40_65_u_2]
  exact refit40_65_u_3
theorem refit40_65_checked3101_3200 : proved 3101 3200 refit40_65 := by
  change skewCheck 3101 3200 287 0 ⟨48,66,18,18,7,12,221⟩ = true
  exact skewCheck_of_vals refit40_65_stats refit40_65_rank refit40_65_u refit40_65_v (by decide +kernel)

def refit40_66 : Device := ⟨⟨115,157,47,47,19,66,293⟩, 559, 1⟩
private theorem refit40_66_stats : triStatsFast 157 47 47 19 = (78010, 7010460, 2335560) := by decide +kernel
private theorem refit40_66_rank_0 : triRankChunk 115 47 47 19 70 88 0 = 361333 := by decide +kernel
private theorem refit40_66_rank_1 : triRankChunk 115 47 47 19 70 18 361333 = 2512884 := by decide +kernel
private theorem refit40_66_rank_2 : triRankChunk 115 47 47 19 18 0 2512884 = 2629449 := by decide +kernel
private theorem refit40_66_rank : triRankFastB 115 157 47 47 19 = 2629449 := by
  apply triRankFastB_of_chunk
  rw [show 157 + 1 = 70 + 88 by decide, triRankChunk_add, Nat.zero_add, refit40_66_rank_0]
  rw [show 88 = 70 + 18 by decide, triRankChunk_add, Nat.zero_add, refit40_66_rank_1]
  exact refit40_66_rank_2
private def cML_refit40_66_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 409, 427, 444, 460, 475, 489, 502, 514, 525, 535, 544, 552, 559, 565, 570, 574, 577, 579]
private def rIL_refit40_66_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547]
private theorem cMF_refit40_66_v : cFastB 47 47 19 204 47 47 = 580 := by decide +kernel
private theorem root_refit40_66_v : Nat.sqrt 580 = 24 := by decide +kernel
private theorem cm_refit40_66_v : buildCMid 47 47 19 204 (nmin (157 + 1) 47) 0 = cML_refit40_66_v := by decide +kernel
private theorem rl_refit40_66_v : buildRInf 66 580 200 1 = rIL_refit40_66_v := by decide +kernel
private theorem refit40_66_v_0 : pluckerChunk 157 47 47 19 204 66 24 cML_refit40_66_v rIL_refit40_66_v 580 26 225 0 0 = (138096, 9507756) := by decide +kernel
private theorem refit40_66_v_1 : pluckerChunk 157 47 47 19 204 66 24 cML_refit40_66_v rIL_refit40_66_v 580 26 199 138096 9507756 = (837878, 59991623) := by decide +kernel
private theorem refit40_66_v_2 : pluckerChunk 157 47 47 19 204 66 24 cML_refit40_66_v rIL_refit40_66_v 580 26 173 837878 59991623 = (1509432, 120012961) := by decide +kernel
private theorem refit40_66_v_3 : pluckerChunk 157 47 47 19 204 66 24 cML_refit40_66_v rIL_refit40_66_v 580 26 147 1509432 120012961 = (1790691, 152235052) := by decide +kernel
private theorem refit40_66_v_4 : pluckerChunk 157 47 47 19 204 66 24 cML_refit40_66_v rIL_refit40_66_v 580 26 121 1790691 152235052 = (1810207, 154921870) := by decide +kernel
private theorem refit40_66_v_5 : pluckerChunk 157 47 47 19 204 66 24 cML_refit40_66_v rIL_refit40_66_v 580 26 95 1810207 154921870 = (1810207, 154921870) := by decide +kernel
private theorem refit40_66_v_6 : pluckerChunk 157 47 47 19 204 66 24 cML_refit40_66_v rIL_refit40_66_v 580 26 69 1810207 154921870 = (1810207, 154921870) := by decide +kernel
private theorem refit40_66_v_7 : pluckerChunk 157 47 47 19 204 66 24 cML_refit40_66_v rIL_refit40_66_v 580 26 43 1810207 154921870 = (1810207, 154921870) := by decide +kernel
private theorem refit40_66_v_8 : pluckerChunk 157 47 47 19 204 66 24 cML_refit40_66_v rIL_refit40_66_v 580 26 17 1810207 154921870 = (1810207, 154921870) := by decide +kernel
private theorem refit40_66_v_9 : pluckerChunk 157 47 47 19 204 66 24 cML_refit40_66_v rIL_refit40_66_v 580 17 0 1810207 154921870 = (1810207, 154921870) := by decide +kernel
private theorem refit40_66_v : pluckerUGFast 157 47 47 19 204 66 = (1810207, 154921870) := by
  apply pluckerUGFast_of_chunk cMF_refit40_66_v root_refit40_66_v cm_refit40_66_v rl_refit40_66_v
  rw [show 47 + 204 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, refit40_66_v_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, refit40_66_v_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, refit40_66_v_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, refit40_66_v_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, refit40_66_v_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, refit40_66_v_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, refit40_66_v_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, refit40_66_v_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, refit40_66_v_8]
  exact refit40_66_v_9
private def cML_refit40_66_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 409, 427, 444, 460, 475, 489, 502, 514, 525, 535, 544, 552, 559, 565, 570, 574, 577, 579]
private def rIL_refit40_66_u : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573]
private theorem cMF_refit40_66_u : cFastB 47 47 19 204 47 47 = 580 := by decide +kernel
private theorem root_refit40_66_u : Nat.sqrt 580 = 24 := by decide +kernel
private theorem cm_refit40_66_u : buildCMid 47 47 19 204 (nmin (157 + 1) 47) 0 = cML_refit40_66_u := by decide +kernel
private theorem rl_refit40_66_u : buildRInf 1 580 200 1 = rIL_refit40_66_u := by decide +kernel
private theorem refit40_66_u_0 : pluckerChunk 157 47 47 19 204 1 24 cML_refit40_66_u rIL_refit40_66_u 580 26 225 0 0 = (250481, 960126) := by decide +kernel
private theorem refit40_66_u_1 : pluckerChunk 157 47 47 19 204 1 24 cML_refit40_66_u rIL_refit40_66_u 580 26 199 250481 960126 = (1644829, 10252575) := by decide +kernel
private theorem refit40_66_u_2 : pluckerChunk 157 47 47 19 204 1 24 cML_refit40_66_u rIL_refit40_66_u 580 26 173 1644829 10252575 = (3410725, 40694118) := by decide +kernel
private theorem refit40_66_u_3 : pluckerChunk 157 47 47 19 204 1 24 cML_refit40_66_u rIL_refit40_66_u 580 26 147 3410725 40694118 = (4832814, 96867145) := by decide +kernel
private theorem refit40_66_u_4 : pluckerChunk 157 47 47 19 204 1 24 cML_refit40_66_u rIL_refit40_66_u 580 26 121 4832814 96867145 = (5863662, 164030527) := by decide +kernel
private theorem refit40_66_u_5 : pluckerChunk 157 47 47 19 204 1 24 cML_refit40_66_u rIL_refit40_66_u 580 26 95 5863662 164030527 = (6502430, 221869165) := by decide +kernel
private theorem refit40_66_u_6 : pluckerChunk 157 47 47 19 204 1 24 cML_refit40_66_u rIL_refit40_66_u 580 26 69 6502430 221869165 = (6762729, 251743468) := by decide +kernel
private theorem refit40_66_u_7 : pluckerChunk 157 47 47 19 204 1 24 cML_refit40_66_u rIL_refit40_66_u 580 26 43 6762729 251743468 = (6788734, 255290075) := by decide +kernel
private theorem refit40_66_u_8 : pluckerChunk 157 47 47 19 204 1 24 cML_refit40_66_u rIL_refit40_66_u 580 26 17 6788734 255290075 = (6788734, 255290075) := by decide +kernel
private theorem refit40_66_u_9 : pluckerChunk 157 47 47 19 204 1 24 cML_refit40_66_u rIL_refit40_66_u 580 17 0 6788734 255290075 = (6788734, 255290075) := by decide +kernel
private theorem refit40_66_u : pluckerUGFast 157 47 47 19 204 1 = (6788734, 255290075) := by
  apply pluckerUGFast_of_chunk cMF_refit40_66_u root_refit40_66_u cm_refit40_66_u rl_refit40_66_u
  rw [show 47 + 204 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, refit40_66_u_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, refit40_66_u_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, refit40_66_u_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, refit40_66_u_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, refit40_66_u_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, refit40_66_u_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, refit40_66_u_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, refit40_66_u_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, refit40_66_u_8]
  exact refit40_66_u_9
theorem refit40_66_checked3101_3200 : proved 3101 3200 refit40_66 := by
  change skewCheck 3101 3200 559 1 ⟨115,157,47,47,19,66,293⟩ = true
  exact skewCheck_of_vals refit40_66_stats refit40_66_rank refit40_66_u refit40_66_v (by decide +kernel)

def refit40_67 : Device := ⟨⟨114,156,47,47,20,28,86⟩, 902, 2⟩
private theorem refit40_67_stats : triStatsFast 156 47 47 20 = (78498, 7015232, 2364166) := by decide +kernel
private theorem refit40_67_rank_0 : triRankChunk 114 47 47 20 70 87 0 = 366121 := by decide +kernel
private theorem refit40_67_rank_1 : triRankChunk 114 47 47 20 70 17 366121 = 2512449 := by decide +kernel
private theorem refit40_67_rank_2 : triRankChunk 114 47 47 20 17 0 2512449 = 2611287 := by decide +kernel
private theorem refit40_67_rank : triRankFastB 114 156 47 47 20 = 2611287 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 70 + 87 by decide, triRankChunk_add, Nat.zero_add, refit40_67_rank_0]
  rw [show 87 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, refit40_67_rank_1]
  exact refit40_67_rank_2
private def cML_refit40_67_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_refit40_67_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547]
private theorem cMF_refit40_67_v : cFastB 47 47 20 203 47 47 = 588 := by decide +kernel
private theorem root_refit40_67_v : Nat.sqrt 588 = 24 := by decide +kernel
private theorem cm_refit40_67_v : buildCMid 47 47 20 203 (nmin (156 + 1) 47) 0 = cML_refit40_67_v := by decide +kernel
private theorem rl_refit40_67_v : buildRInf 28 588 200 1 = rIL_refit40_67_v := by decide +kernel
private theorem refit40_67_v_0 : pluckerChunk 156 47 47 20 203 28 24 cML_refit40_67_v rIL_refit40_67_v 588 26 224 0 0 = (202069, 6231357) := by decide +kernel
private theorem refit40_67_v_1 : pluckerChunk 156 47 47 20 203 28 24 cML_refit40_67_v rIL_refit40_67_v 588 26 198 202069 6231357 = (1302273, 43649173) := by decide +kernel
private theorem refit40_67_v_2 : pluckerChunk 156 47 47 20 203 28 24 cML_refit40_67_v rIL_refit40_67_v 588 26 172 1302273 43649173 = (2550615, 107953523) := by decide +kernel
private theorem refit40_67_v_3 : pluckerChunk 156 47 47 20 203 28 24 cML_refit40_67_v rIL_refit40_67_v 588 26 146 2550615 107953523 = (3401465, 173772367) := by decide +kernel
private theorem refit40_67_v_4 : pluckerChunk 156 47 47 20 203 28 24 cML_refit40_67_v rIL_refit40_67_v 588 26 120 3401465 173772367 = (3854828, 220435940) := by decide +kernel
private theorem refit40_67_v_5 : pluckerChunk 156 47 47 20 203 28 24 cML_refit40_67_v rIL_refit40_67_v 588 26 94 3854828 220435940 = (3949117, 232371463) := by decide +kernel
private theorem refit40_67_v_6 : pluckerChunk 156 47 47 20 203 28 24 cML_refit40_67_v rIL_refit40_67_v 588 26 68 3949117 232371463 = (3949117, 232371463) := by decide +kernel
private theorem refit40_67_v_7 : pluckerChunk 156 47 47 20 203 28 24 cML_refit40_67_v rIL_refit40_67_v 588 26 42 3949117 232371463 = (3949117, 232371463) := by decide +kernel
private theorem refit40_67_v_8 : pluckerChunk 156 47 47 20 203 28 24 cML_refit40_67_v rIL_refit40_67_v 588 26 16 3949117 232371463 = (3949117, 232371463) := by decide +kernel
private theorem refit40_67_v_9 : pluckerChunk 156 47 47 20 203 28 24 cML_refit40_67_v rIL_refit40_67_v 588 16 0 3949117 232371463 = (3949117, 232371463) := by decide +kernel
private theorem refit40_67_v : pluckerUGFast 156 47 47 20 203 28 = (3949117, 232371463) := by
  apply pluckerUGFast_of_chunk cMF_refit40_67_v root_refit40_67_v cm_refit40_67_v rl_refit40_67_v
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, refit40_67_v_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, refit40_67_v_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, refit40_67_v_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, refit40_67_v_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, refit40_67_v_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, refit40_67_v_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, refit40_67_v_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, refit40_67_v_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, refit40_67_v_8]
  exact refit40_67_v_9
private def cML_refit40_67_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_refit40_67_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567]
private theorem cMF_refit40_67_u : cFastB 47 47 20 203 47 47 = 588 := by decide +kernel
private theorem root_refit40_67_u : Nat.sqrt 588 = 24 := by decide +kernel
private theorem cm_refit40_67_u : buildCMid 47 47 20 203 (nmin (156 + 1) 47) 0 = cML_refit40_67_u := by decide +kernel
private theorem rl_refit40_67_u : buildRInf 2 588 200 1 = rIL_refit40_67_u := by decide +kernel
private theorem refit40_67_u_0 : pluckerChunk 156 47 47 20 203 2 24 cML_refit40_67_u rIL_refit40_67_u 588 26 224 0 0 = (247023, 1193961) := by decide +kernel
private theorem refit40_67_u_1 : pluckerChunk 156 47 47 20 203 2 24 cML_refit40_67_u rIL_refit40_67_u 588 26 198 247023 1193961 = (1628846, 11769507) := by decide +kernel
private theorem refit40_67_u_2 : pluckerChunk 156 47 47 20 203 2 24 cML_refit40_67_u rIL_refit40_67_u 588 26 172 1628846 11769507 = (3378619, 44720976) := by decide +kernel
private theorem refit40_67_u_3 : pluckerChunk 156 47 47 20 203 2 24 cML_refit40_67_u rIL_refit40_67_u 588 26 146 3378619 44720976 = (4769766, 102850460) := by decide +kernel
private theorem refit40_67_u_4 : pluckerChunk 156 47 47 20 203 2 24 cML_refit40_67_u rIL_refit40_67_u 588 26 120 4769766 102850460 = (5763824, 169907944) := by decide +kernel
private theorem refit40_67_u_5 : pluckerChunk 156 47 47 20 203 2 24 cML_refit40_67_u rIL_refit40_67_u 588 26 94 5763824 169907944 = (6360395, 225257215) := by decide +kernel
private theorem refit40_67_u_6 : pluckerChunk 156 47 47 20 203 2 24 cML_refit40_67_u rIL_refit40_67_u 588 26 68 6360395 225257215 = (6580342, 250937954) := by decide +kernel
private theorem refit40_67_u_7 : pluckerChunk 156 47 47 20 203 2 24 cML_refit40_67_u rIL_refit40_67_u 588 26 42 6580342 250937954 = (6595266, 253001338) := by decide +kernel
private theorem refit40_67_u_8 : pluckerChunk 156 47 47 20 203 2 24 cML_refit40_67_u rIL_refit40_67_u 588 26 16 6595266 253001338 = (6595266, 253001338) := by decide +kernel
private theorem refit40_67_u_9 : pluckerChunk 156 47 47 20 203 2 24 cML_refit40_67_u rIL_refit40_67_u 588 16 0 6595266 253001338 = (6595266, 253001338) := by decide +kernel
private theorem refit40_67_u : pluckerUGFast 156 47 47 20 203 2 = (6595266, 253001338) := by
  apply pluckerUGFast_of_chunk cMF_refit40_67_u root_refit40_67_u cm_refit40_67_u rl_refit40_67_u
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, refit40_67_u_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, refit40_67_u_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, refit40_67_u_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, refit40_67_u_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, refit40_67_u_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, refit40_67_u_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, refit40_67_u_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, refit40_67_u_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, refit40_67_u_8]
  exact refit40_67_u_9
theorem refit40_67_checked3101_3200 : proved 3101 3200 refit40_67 := by
  change skewCheck 3101 3200 902 2 ⟨114,156,47,47,20,28,86⟩ = true
  exact skewCheck_of_vals refit40_67_stats refit40_67_rank refit40_67_u refit40_67_v (by decide +kernel)

def refit40_68 : Device := ⟨⟨95,130,37,37,14,22,90⟩, 300, 0⟩
private theorem refit40_68_stats : triStatsFast 130 37 37 14 = (40500, 2995140, 945780) := by decide +kernel
private theorem refit40_68_rank_0 : triRankChunk 95 37 37 14 70 61 0 = 271375 := by decide +kernel
private theorem refit40_68_rank_1 : triRankChunk 95 37 37 14 61 0 271375 = 1136339 := by decide +kernel
private theorem refit40_68_rank : triRankFastB 95 130 37 37 14 = 1136339 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 70 + 61 by decide, triRankChunk_add, Nat.zero_add, refit40_68_rank_0]
  exact refit40_68_rank_1
private def cML_refit40_68_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 269, 282, 294, 305, 315, 324, 332, 339, 345, 350, 354, 357, 359]
private def rIL_refit40_68_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331]
private theorem cMF_refit40_68_v : cFastB 37 37 14 167 37 37 = 360 := by decide +kernel
private theorem root_refit40_68_v : Nat.sqrt 360 = 18 := by decide +kernel
private theorem cm_refit40_68_v : buildCMid 37 37 14 167 (nmin (130 + 1) 37) 0 = cML_refit40_68_v := by decide +kernel
private theorem rl_refit40_68_v : buildRInf 22 360 200 1 = rIL_refit40_68_v := by decide +kernel
private theorem refit40_68_v_0 : pluckerChunk 130 37 37 14 167 22 18 cML_refit40_68_v rIL_refit40_68_v 360 26 178 0 0 = (167489, 4160883) := by decide +kernel
private theorem refit40_68_v_1 : pluckerChunk 130 37 37 14 167 22 18 cML_refit40_68_v rIL_refit40_68_v 360 26 152 167489 4160883 = (853176, 25673222) := by decide +kernel
private theorem refit40_68_v_2 : pluckerChunk 130 37 37 14 167 22 18 cML_refit40_68_v rIL_refit40_68_v 360 26 126 853176 25673222 = (1392260, 54930736) := by decide +kernel
private theorem refit40_68_v_3 : pluckerChunk 130 37 37 14 167 22 18 cML_refit40_68_v rIL_refit40_68_v 360 26 100 1392260 54930736 = (1687984, 78515258) := by decide +kernel
private theorem refit40_68_v_4 : pluckerChunk 130 37 37 14 167 22 18 cML_refit40_68_v rIL_refit40_68_v 360 26 74 1687984 78515258 = (1754989, 85403848) := by decide +kernel
private theorem refit40_68_v_5 : pluckerChunk 130 37 37 14 167 22 18 cML_refit40_68_v rIL_refit40_68_v 360 26 48 1754989 85403848 = (1754989, 85403848) := by decide +kernel
private theorem refit40_68_v_6 : pluckerChunk 130 37 37 14 167 22 18 cML_refit40_68_v rIL_refit40_68_v 360 26 22 1754989 85403848 = (1754989, 85403848) := by decide +kernel
private theorem refit40_68_v_7 : pluckerChunk 130 37 37 14 167 22 18 cML_refit40_68_v rIL_refit40_68_v 360 22 0 1754989 85403848 = (1754989, 85403848) := by decide +kernel
private theorem refit40_68_v : pluckerUGFast 130 37 37 14 167 22 = (1754989, 85403848) := by
  apply pluckerUGFast_of_chunk cMF_refit40_68_v root_refit40_68_v cm_refit40_68_v rl_refit40_68_v
  rw [show 37 + 167 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, refit40_68_v_0]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, refit40_68_v_1]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, refit40_68_v_2]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, refit40_68_v_3]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, refit40_68_v_4]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, refit40_68_v_5]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, refit40_68_v_6]
  exact refit40_68_v_7
private def cML_refit40_68_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 269, 282, 294, 305, 315, 324, 332, 339, 345, 350, 354, 357, 359]
private def rIL_refit40_68_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342]
private theorem cMF_refit40_68_u : cFastB 37 37 14 167 37 37 = 360 := by decide +kernel
private theorem root_refit40_68_u : Nat.sqrt 360 = 18 := by decide +kernel
private theorem cm_refit40_68_u : buildCMid 37 37 14 167 (nmin (130 + 1) 37) 0 = cML_refit40_68_u := by decide +kernel
private theorem rl_refit40_68_u : buildRInf 0 360 200 1 = rIL_refit40_68_u := by decide +kernel
private theorem refit40_68_u_0 : pluckerChunk 130 37 37 14 167 0 18 cML_refit40_68_u rIL_refit40_68_u 360 26 178 0 0 = (205527, 583155) := by decide +kernel
private theorem refit40_68_u_1 : pluckerChunk 130 37 37 14 167 0 18 cML_refit40_68_u rIL_refit40_68_u 360 26 152 205527 583155 = (1096895, 6839125) := by decide +kernel
private theorem refit40_68_u_2 : pluckerChunk 130 37 37 14 167 0 18 cML_refit40_68_u rIL_refit40_68_u 360 26 126 1096895 6839125 = (1927480, 26109683) := by decide +kernel
private theorem refit40_68_u_3 : pluckerChunk 130 37 37 14 167 0 18 cML_refit40_68_u rIL_refit40_68_u 360 26 100 1927480 26109683 = (2520046, 54669461) := by decide +kernel
private theorem refit40_68_u_4 : pluckerChunk 130 37 37 14 167 0 18 cML_refit40_68_u rIL_refit40_68_u 360 26 74 2520046 54669461 = (2869252, 80337311) := by decide +kernel
private theorem refit40_68_u_5 : pluckerChunk 130 37 37 14 167 0 18 cML_refit40_68_u rIL_refit40_68_u 360 26 48 2869252 80337311 = (2986109, 91680106) := by decide +kernel
private theorem refit40_68_u_6 : pluckerChunk 130 37 37 14 167 0 18 cML_refit40_68_u rIL_refit40_68_u 360 26 22 2986109 91680106 = (2989939, 92131627) := by decide +kernel
private theorem refit40_68_u_7 : pluckerChunk 130 37 37 14 167 0 18 cML_refit40_68_u rIL_refit40_68_u 360 22 0 2989939 92131627 = (2989939, 92131627) := by decide +kernel
private theorem refit40_68_u : pluckerUGFast 130 37 37 14 167 0 = (2989939, 92131627) := by
  apply pluckerUGFast_of_chunk cMF_refit40_68_u root_refit40_68_u cm_refit40_68_u rl_refit40_68_u
  rw [show 37 + 167 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, refit40_68_u_0]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, refit40_68_u_1]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, refit40_68_u_2]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, refit40_68_u_3]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, refit40_68_u_4]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, refit40_68_u_5]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, refit40_68_u_6]
  exact refit40_68_u_7
theorem refit40_68_checked3101_3200 : proved 3101 3200 refit40_68 := by
  change skewCheck 3101 3200 300 0 ⟨95,130,37,37,14,22,90⟩ = true
  exact skewCheck_of_vals refit40_68_stats refit40_68_rank refit40_68_u refit40_68_v (by decide +kernel)

def refit40_69 : Device := ⟨⟨70,96,28,28,11,14,74⟩, 271, 0⟩
private theorem refit40_69_stats : triStatsFast 96 28 28 11 = (17928, 981846, 317470) := by decide +kernel
private theorem refit40_69_rank_0 : triRankChunk 70 28 28 11 70 27 0 = 224500 := by decide +kernel
private theorem refit40_69_rank_1 : triRankChunk 70 28 28 11 27 0 224500 = 369137 := by decide +kernel
private theorem refit40_69_rank : triRankFastB 70 96 28 28 11 = 369137 := by
  apply triRankFastB_of_chunk
  rw [show 96 + 1 = 70 + 27 by decide, triRankChunk_add, Nat.zero_add, refit40_69_rank_0]
  exact refit40_69_rank_1
private def cML_refit40_69_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_refit40_69_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214]
private theorem cMF_refit40_69_v : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem root_refit40_69_v : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_refit40_69_v : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_refit40_69_v := by decide +kernel
private theorem rl_refit40_69_v : buildRInf 14 216 200 1 = rIL_refit40_69_v := by decide +kernel
private theorem refit40_69_v_0 : pluckerChunk 96 28 28 11 124 14 14 cML_refit40_69_v rIL_refit40_69_v 216 26 126 0 0 = (122313, 2062687) := by decide +kernel
private theorem refit40_69_v_1 : pluckerChunk 96 28 28 11 124 14 14 cML_refit40_69_v rIL_refit40_69_v 216 26 100 122313 2062687 = (424786, 10546124) := by decide +kernel
private theorem refit40_69_v_2 : pluckerChunk 96 28 28 11 124 14 14 cML_refit40_69_v rIL_refit40_69_v 216 26 74 424786 10546124 = (583776, 18988480) := by decide +kernel
private theorem refit40_69_v_3 : pluckerChunk 96 28 28 11 124 14 14 cML_refit40_69_v rIL_refit40_69_v 216 26 48 583776 18988480 = (610814, 21008778) := by decide +kernel
private theorem refit40_69_v_4 : pluckerChunk 96 28 28 11 124 14 14 cML_refit40_69_v rIL_refit40_69_v 216 26 22 610814 21008778 = (610814, 21008778) := by decide +kernel
private theorem refit40_69_v_5 : pluckerChunk 96 28 28 11 124 14 14 cML_refit40_69_v rIL_refit40_69_v 216 22 0 610814 21008778 = (610814, 21008778) := by decide +kernel
private theorem refit40_69_v : pluckerUGFast 96 28 28 11 124 14 = (610814, 21008778) := by
  apply pluckerUGFast_of_chunk cMF_refit40_69_v root_refit40_69_v cm_refit40_69_v rl_refit40_69_v
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, refit40_69_v_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, refit40_69_v_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, refit40_69_v_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, refit40_69_v_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, refit40_69_v_4]
  exact refit40_69_v_5
private def cML_refit40_69_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_refit40_69_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210]
private theorem cMF_refit40_69_u : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem root_refit40_69_u : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_refit40_69_u : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_refit40_69_u := by decide +kernel
private theorem rl_refit40_69_u : buildRInf 0 216 200 1 = rIL_refit40_69_u := by decide +kernel
private theorem refit40_69_u_0 : pluckerChunk 96 28 28 11 124 0 14 cML_refit40_69_u rIL_refit40_69_u 216 26 126 0 0 = (146487, 417727) := by decide +kernel
private theorem refit40_69_u_1 : pluckerChunk 96 28 28 11 124 0 14 cML_refit40_69_u rIL_refit40_69_u 216 26 100 146487 417727 = (552233, 4491284) := by decide +kernel
private theorem refit40_69_u_2 : pluckerChunk 96 28 28 11 124 0 14 cML_refit40_69_u rIL_refit40_69_u 216 26 74 552233 4491284 = (830864, 13452235) := by decide +kernel
private theorem refit40_69_u_3 : pluckerChunk 96 28 28 11 124 0 14 cML_refit40_69_u rIL_refit40_69_u 216 26 48 830864 13452235 = (963620, 20995635) := by decide +kernel
private theorem refit40_69_u_4 : pluckerChunk 96 28 28 11 124 0 14 cML_refit40_69_u rIL_refit40_69_u 216 26 22 963620 20995635 = (980815, 22327156) := by decide +kernel
private theorem refit40_69_u_5 : pluckerChunk 96 28 28 11 124 0 14 cML_refit40_69_u rIL_refit40_69_u 216 22 0 980815 22327156 = (980815, 22327156) := by decide +kernel
private theorem refit40_69_u : pluckerUGFast 96 28 28 11 124 0 = (980815, 22327156) := by
  apply pluckerUGFast_of_chunk cMF_refit40_69_u root_refit40_69_u cm_refit40_69_u rl_refit40_69_u
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, refit40_69_u_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, refit40_69_u_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, refit40_69_u_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, refit40_69_u_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, refit40_69_u_4]
  exact refit40_69_u_5
theorem refit40_69_checked3101_3200 : proved 3101 3200 refit40_69 := by
  change skewCheck 3101 3200 271 0 ⟨70,96,28,28,11,14,74⟩ = true
  exact skewCheck_of_vals refit40_69_stats refit40_69_rank refit40_69_u refit40_69_v (by decide +kernel)

def refit40_70 : Device := ⟨⟨42,58,16,16,6,4,69⟩, 300, 0⟩
private theorem refit40_70_stats : triStatsFast 58 16 16 6 = (3927, 129052, 39263) := by decide +kernel
private theorem refit40_70_rank_0 : triRankChunk 42 16 16 6 59 0 0 = 48930 := by decide +kernel
private theorem refit40_70_rank : triRankFastB 42 58 16 16 6 = 48930 := by
  apply triRankFastB_of_chunk
  exact refit40_70_rank_0
private def cML_refit40_70_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_refit40_70_v : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70]
private theorem cMF_refit40_70_v : cFastB 16 16 6 74 16 16 = 77 := by decide +kernel
private theorem root_refit40_70_v : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_refit40_70_v : buildCMid 16 16 6 74 (nmin (58 + 1) 16) 0 = cML_refit40_70_v := by decide +kernel
private theorem rl_refit40_70_v : buildRInf 4 77 200 1 = rIL_refit40_70_v := by decide +kernel
private theorem refit40_70_v_0 : pluckerChunk 58 16 16 6 74 4 8 cML_refit40_70_v rIL_refit40_70_v 77 26 64 0 0 = (51834, 458280) := by decide +kernel
private theorem refit40_70_v_1 : pluckerChunk 58 16 16 6 74 4 8 cML_refit40_70_v rIL_refit40_70_v 77 26 38 51834 458280 = (96437, 1632180) := by decide +kernel
private theorem refit40_70_v_2 : pluckerChunk 58 16 16 6 74 4 8 cML_refit40_70_v rIL_refit40_70_v 77 26 12 96437 1632180 = (100064, 1798551) := by decide +kernel
private theorem refit40_70_v_3 : pluckerChunk 58 16 16 6 74 4 8 cML_refit40_70_v rIL_refit40_70_v 77 12 0 100064 1798551 = (100064, 1798551) := by decide +kernel
private theorem refit40_70_v : pluckerUGFast 58 16 16 6 74 4 = (100064, 1798551) := by
  apply pluckerUGFast_of_chunk cMF_refit40_70_v root_refit40_70_v cm_refit40_70_v rl_refit40_70_v
  rw [show 16 + 74 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, refit40_70_v_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, refit40_70_v_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, refit40_70_v_2]
  exact refit40_70_v_3
private def cML_refit40_70_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_refit40_70_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_refit40_70_u : cFastB 16 16 6 74 16 16 = 77 := by decide +kernel
private theorem root_refit40_70_u : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_refit40_70_u : buildCMid 16 16 6 74 (nmin (58 + 1) 16) 0 = cML_refit40_70_u := by decide +kernel
private theorem rl_refit40_70_u : buildRInf 0 77 200 1 = rIL_refit40_70_u := by decide +kernel
private theorem refit40_70_u_0 : pluckerChunk 58 16 16 6 74 0 8 cML_refit40_70_u rIL_refit40_70_u 77 26 64 0 0 = (57995, 226687) := by decide +kernel
private theorem refit40_70_u_1 : pluckerChunk 58 16 16 6 74 0 8 cML_refit40_70_u rIL_refit40_70_u 77 26 38 57995 226687 = (117476, 1378377) := by decide +kernel
private theorem refit40_70_u_2 : pluckerChunk 58 16 16 6 74 0 8 cML_refit40_70_u rIL_refit40_70_u 77 26 12 117476 1378377 = (128905, 1838945) := by decide +kernel
private theorem refit40_70_u_3 : pluckerChunk 58 16 16 6 74 0 8 cML_refit40_70_u rIL_refit40_70_u 77 12 0 128905 1838945 = (128905, 1838945) := by decide +kernel
private theorem refit40_70_u : pluckerUGFast 58 16 16 6 74 0 = (128905, 1838945) := by
  apply pluckerUGFast_of_chunk cMF_refit40_70_u root_refit40_70_u cm_refit40_70_u rl_refit40_70_u
  rw [show 16 + 74 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, refit40_70_u_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, refit40_70_u_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, refit40_70_u_2]
  exact refit40_70_u_3
theorem refit40_70_checked3101_3200 : proved 3101 3200 refit40_70 := by
  change skewCheck 3101 3200 300 0 ⟨42,58,16,16,6,4,69⟩ = true
  exact skewCheck_of_vals refit40_70_stats refit40_70_rank refit40_70_u refit40_70_v (by decide +kernel)


end Koala7039.Projection.Cases
