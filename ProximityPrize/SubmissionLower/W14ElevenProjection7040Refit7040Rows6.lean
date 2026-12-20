import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows5
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refit40_36 : Device := ⟨⟨101,138,41,41,17,22,91⟩, 392, 2⟩
private theorem refit40_36_stats : triStatsFast 138 41 41 17 = (53325, 4208250, 1396086) := by decide +kernel
private theorem refit40_36_rank_0 : triRankChunk 101 41 41 17 70 69 0 = 323960 := by decide +kernel
private theorem refit40_36_rank_1 : triRankChunk 101 41 41 17 69 0 323960 = 1580444 := by decide +kernel
private theorem refit40_36_rank : triRankFastB 101 138 41 41 17 = 1580444 := by
  apply triRankFastB_of_chunk
  rw [show 138 + 1 = 70 + 69 by decide, triRankChunk_add, Nat.zero_add, refit40_36_rank_0]
  exact refit40_36_rank_1
private def cML_refit40_36_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_refit40_36_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431]
private theorem cMF_refit40_36_v : cFastB 41 41 17 179 41 41 = 450 := by decide +kernel
private theorem root_refit40_36_v : Nat.sqrt 450 = 21 := by decide +kernel
private theorem cm_refit40_36_v : buildCMid 41 41 17 179 (nmin (138 + 1) 41) 0 = cML_refit40_36_v := by decide +kernel
private theorem rl_refit40_36_v : buildRInf 22 450 200 1 = rIL_refit40_36_v := by decide +kernel
private theorem refit40_36_v_0 : pluckerChunk 138 41 41 17 179 22 21 cML_refit40_36_v rIL_refit40_36_v 450 26 194 0 0 = (181321, 4504107) := by decide +kernel
private theorem refit40_36_v_1 : pluckerChunk 138 41 41 17 179 22 21 cML_refit40_36_v rIL_refit40_36_v 450 26 168 181321 4504107 = (1049026, 30261697) := by decide +kernel
private theorem refit40_36_v_2 : pluckerChunk 138 41 41 17 179 22 21 cML_refit40_36_v rIL_refit40_36_v 450 26 142 1049026 30261697 = (1836774, 70177534) := by decide +kernel
private theorem refit40_36_v_3 : pluckerChunk 138 41 41 17 179 22 21 cML_refit40_36_v rIL_refit40_36_v 450 26 116 1836774 70177534 = (2320322, 107099367) := by decide +kernel
private theorem refit40_36_v_4 : pluckerChunk 138 41 41 17 179 22 21 cML_refit40_36_v rIL_refit40_36_v 450 26 90 2320322 107099367 = (2502071, 125464999) := by decide +kernel
private theorem refit40_36_v_5 : pluckerChunk 138 41 41 17 179 22 21 cML_refit40_36_v rIL_refit40_36_v 450 26 64 2502071 125464999 = (2508386, 126246809) := by decide +kernel
private theorem refit40_36_v_6 : pluckerChunk 138 41 41 17 179 22 21 cML_refit40_36_v rIL_refit40_36_v 450 26 38 2508386 126246809 = (2508386, 126246809) := by decide +kernel
private theorem refit40_36_v_7 : pluckerChunk 138 41 41 17 179 22 21 cML_refit40_36_v rIL_refit40_36_v 450 26 12 2508386 126246809 = (2508386, 126246809) := by decide +kernel
private theorem refit40_36_v_8 : pluckerChunk 138 41 41 17 179 22 21 cML_refit40_36_v rIL_refit40_36_v 450 12 0 2508386 126246809 = (2508386, 126246809) := by decide +kernel
private theorem refit40_36_v : pluckerUGFast 138 41 41 17 179 22 = (2508386, 126246809) := by
  apply pluckerUGFast_of_chunk cMF_refit40_36_v root_refit40_36_v cm_refit40_36_v rl_refit40_36_v
  rw [show 41 + 179 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, refit40_36_v_0]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, refit40_36_v_1]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, refit40_36_v_2]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, refit40_36_v_3]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, refit40_36_v_4]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, refit40_36_v_5]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, refit40_36_v_6]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, refit40_36_v_7]
  exact refit40_36_v_8
private def cML_refit40_36_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_refit40_36_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432]
private theorem cMF_refit40_36_u : cFastB 41 41 17 179 41 41 = 450 := by decide +kernel
private theorem root_refit40_36_u : Nat.sqrt 450 = 21 := by decide +kernel
private theorem cm_refit40_36_u : buildCMid 41 41 17 179 (nmin (138 + 1) 41) 0 = cML_refit40_36_u := by decide +kernel
private theorem rl_refit40_36_u : buildRInf 2 450 200 1 = rIL_refit40_36_u := by decide +kernel
private theorem refit40_36_u_0 : pluckerChunk 138 41 41 17 179 2 21 cML_refit40_36_u rIL_refit40_36_u 450 26 194 0 0 = (215901, 1044147) := by decide +kernel
private theorem refit40_36_u_1 : pluckerChunk 138 41 41 17 179 2 21 cML_refit40_36_u rIL_refit40_36_u 450 26 168 215901 1044147 = (1287942, 10116816) := by decide +kernel
private theorem refit40_36_u_2 : pluckerChunk 138 41 41 17 179 2 21 cML_refit40_36_u rIL_refit40_36_u 450 26 142 1287942 10116816 = (2391327, 36274071) := by decide +kernel
private theorem refit40_36_u_3 : pluckerChunk 138 41 41 17 179 2 21 cML_refit40_36_u rIL_refit40_36_u 450 26 116 2391327 36274071 = (3199381, 75487284) := by decide +kernel
private theorem refit40_36_u_4 : pluckerChunk 138 41 41 17 179 2 21 cML_refit40_36_u rIL_refit40_36_u 450 26 90 3199381 75487284 = (3703235, 112762405) := by decide +kernel
private theorem refit40_36_u_5 : pluckerChunk 138 41 41 17 179 2 21 cML_refit40_36_u rIL_refit40_36_u 450 26 64 3703235 112762405 = (3909013, 132967542) := by decide +kernel
private theorem refit40_36_u_6 : pluckerChunk 138 41 41 17 179 2 21 cML_refit40_36_u rIL_refit40_36_u 450 26 38 3909013 132967542 = (3927187, 135136117) := by decide +kernel
private theorem refit40_36_u_7 : pluckerChunk 138 41 41 17 179 2 21 cML_refit40_36_u rIL_refit40_36_u 450 26 12 3927187 135136117 = (3927187, 135136117) := by decide +kernel
private theorem refit40_36_u_8 : pluckerChunk 138 41 41 17 179 2 21 cML_refit40_36_u rIL_refit40_36_u 450 12 0 3927187 135136117 = (3927187, 135136117) := by decide +kernel
private theorem refit40_36_u : pluckerUGFast 138 41 41 17 179 2 = (3927187, 135136117) := by
  apply pluckerUGFast_of_chunk cMF_refit40_36_u root_refit40_36_u cm_refit40_36_u rl_refit40_36_u
  rw [show 41 + 179 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, refit40_36_u_0]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, refit40_36_u_1]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, refit40_36_u_2]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, refit40_36_u_3]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, refit40_36_u_4]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, refit40_36_u_5]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, refit40_36_u_6]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, refit40_36_u_7]
  exact refit40_36_u_8
theorem refit40_36_checked3101_3200 : proved 3101 3200 refit40_36 := by
  change skewCheck 3101 3200 392 2 ⟨101,138,41,41,17,22,91⟩ = true
  exact skewCheck_of_vals refit40_36_stats refit40_36_rank refit40_36_u refit40_36_v (by decide +kernel)

def refit40_37 : Device := ⟨⟨74,101,29,29,12,15,94⟩, 392, 2⟩
private theorem refit40_37_stats : triStatsFast 101 29 29 12 = (20475, 1177644, 378313) := by decide +kernel
private theorem refit40_37_rank_0 : triRankChunk 74 29 29 12 70 32 0 = 234636 := by decide +kernel
private theorem refit40_37_rank_1 : triRankChunk 74 29 29 12 32 0 234636 = 449292 := by decide +kernel
private theorem refit40_37_rank : triRankFastB 74 101 29 29 12 = 449292 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, refit40_37_rank_0]
  exact refit40_37_rank_1
private def cML_refit40_37_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_refit40_37_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216]
private theorem cMF_refit40_37_v : cFastB 29 29 12 130 29 29 = 234 := by decide +kernel
private theorem root_refit40_37_v : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_refit40_37_v : buildCMid 29 29 12 130 (nmin (101 + 1) 29) 0 = cML_refit40_37_v := by decide +kernel
private theorem rl_refit40_37_v : buildRInf 15 234 200 1 = rIL_refit40_37_v := by decide +kernel
private theorem refit40_37_v_0 : pluckerChunk 101 29 29 12 130 15 15 cML_refit40_37_v rIL_refit40_37_v 234 26 133 0 0 = (129451, 2310860) := by decide +kernel
private theorem refit40_37_v_1 : pluckerChunk 101 29 29 12 130 15 15 cML_refit40_37_v rIL_refit40_37_v 234 26 107 129451 2310860 = (481190, 12276108) := by decide +kernel
private theorem refit40_37_v_2 : pluckerChunk 101 29 29 12 130 15 15 cML_refit40_37_v rIL_refit40_37_v 234 26 81 481190 12276108 = (680584, 22916569) := by decide +kernel
private theorem refit40_37_v_3 : pluckerChunk 101 29 29 12 130 15 15 cML_refit40_37_v rIL_refit40_37_v 234 26 55 680584 22916569 = (728354, 26544176) := by decide +kernel
private theorem refit40_37_v_4 : pluckerChunk 101 29 29 12 130 15 15 cML_refit40_37_v rIL_refit40_37_v 234 26 29 728354 26544176 = (728354, 26544176) := by decide +kernel
private theorem refit40_37_v_5 : pluckerChunk 101 29 29 12 130 15 15 cML_refit40_37_v rIL_refit40_37_v 234 26 3 728354 26544176 = (728354, 26544176) := by decide +kernel
private theorem refit40_37_v_6 : pluckerChunk 101 29 29 12 130 15 15 cML_refit40_37_v rIL_refit40_37_v 234 3 0 728354 26544176 = (728354, 26544176) := by decide +kernel
private theorem refit40_37_v : pluckerUGFast 101 29 29 12 130 15 = (728354, 26544176) := by
  apply pluckerUGFast_of_chunk cMF_refit40_37_v root_refit40_37_v cm_refit40_37_v rl_refit40_37_v
  rw [show 29 + 130 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, refit40_37_v_0]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, refit40_37_v_1]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, refit40_37_v_2]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, refit40_37_v_3]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, refit40_37_v_4]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, refit40_37_v_5]
  exact refit40_37_v_6
private def cML_refit40_37_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_refit40_37_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231]
private theorem cMF_refit40_37_u : cFastB 29 29 12 130 29 29 = 234 := by decide +kernel
private theorem root_refit40_37_u : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_refit40_37_u : buildCMid 29 29 12 130 (nmin (101 + 1) 29) 0 = cML_refit40_37_u := by decide +kernel
private theorem rl_refit40_37_u : buildRInf 2 234 200 1 = rIL_refit40_37_u := by decide +kernel
private theorem refit40_37_u_0 : pluckerChunk 101 29 29 12 130 2 15 cML_refit40_37_u rIL_refit40_37_u 234 26 133 0 0 = (151928, 736196) := by decide +kernel
private theorem refit40_37_u_1 : pluckerChunk 101 29 29 12 130 2 15 cML_refit40_37_u rIL_refit40_37_u 234 26 107 151928 736196 = (599404, 6426642) := by decide +kernel
private theorem refit40_37_u_2 : pluckerChunk 101 29 29 12 130 2 15 cML_refit40_37_u rIL_refit40_37_u 234 26 81 599404 6426642 = (906282, 17444545) := by decide +kernel
private theorem refit40_37_u_3 : pluckerChunk 101 29 29 12 130 2 15 cML_refit40_37_u rIL_refit40_37_u 234 26 55 906282 17444545 = (1055014, 26469102) := by decide +kernel
private theorem refit40_37_u_4 : pluckerChunk 101 29 29 12 130 2 15 cML_refit40_37_u rIL_refit40_37_u 234 26 29 1055014 26469102 = (1075507, 28140279) := by decide +kernel
private theorem refit40_37_u_5 : pluckerChunk 101 29 29 12 130 2 15 cML_refit40_37_u rIL_refit40_37_u 234 26 3 1075507 28140279 = (1075507, 28140279) := by decide +kernel
private theorem refit40_37_u_6 : pluckerChunk 101 29 29 12 130 2 15 cML_refit40_37_u rIL_refit40_37_u 234 3 0 1075507 28140279 = (1075507, 28140279) := by decide +kernel
private theorem refit40_37_u : pluckerUGFast 101 29 29 12 130 2 = (1075507, 28140279) := by
  apply pluckerUGFast_of_chunk cMF_refit40_37_u root_refit40_37_u cm_refit40_37_u rl_refit40_37_u
  rw [show 29 + 130 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, refit40_37_u_0]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, refit40_37_u_1]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, refit40_37_u_2]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, refit40_37_u_3]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, refit40_37_u_4]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, refit40_37_u_5]
  exact refit40_37_u_6
theorem refit40_37_checked3101_3200 : proved 3101 3200 refit40_37 := by
  change skewCheck 3101 3200 392 2 ⟨74,101,29,29,12,15,94⟩ = true
  exact skewCheck_of_vals refit40_37_stats refit40_37_rank refit40_37_u refit40_37_v (by decide +kernel)

def refit40_38 : Device := ⟨⟨73,100,29,29,10,12,89⟩, 392, 2⟩
private theorem refit40_38_stats : triStatsFast 100 29 29 10 = (19030, 1084710, 342540) := by decide +kernel
private theorem refit40_38_rank_0 : triRankChunk 73 29 29 10 70 31 0 = 220879 := by decide +kernel
private theorem refit40_38_rank_1 : triRankChunk 73 29 29 10 31 0 220879 = 409859 := by decide +kernel
private theorem refit40_38_rank : triRankFastB 73 100 29 29 10 = 409859 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, refit40_38_rank_0]
  exact refit40_38_rank_1
private def cML_refit40_38_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_refit40_38_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207]
private theorem cMF_refit40_38_v : cFastB 29 29 10 129 29 29 = 220 := by decide +kernel
private theorem root_refit40_38_v : Nat.sqrt 220 = 14 := by decide +kernel
private theorem cm_refit40_38_v : buildCMid 29 29 10 129 (nmin (100 + 1) 29) 0 = cML_refit40_38_v := by decide +kernel
private theorem rl_refit40_38_v : buildRInf 12 220 200 1 = rIL_refit40_38_v := by decide +kernel
private theorem refit40_38_v_0 : pluckerChunk 100 29 29 10 129 12 14 cML_refit40_38_v rIL_refit40_38_v 220 26 132 0 0 = (131871, 1964042) := by decide +kernel
private theorem refit40_38_v_1 : pluckerChunk 100 29 29 10 129 12 14 cML_refit40_38_v rIL_refit40_38_v 220 26 106 131871 1964042 = (472739, 10708876) := by decide +kernel
private theorem refit40_38_v_2 : pluckerChunk 100 29 29 10 129 12 14 cML_refit40_38_v rIL_refit40_38_v 220 26 80 472739 10708876 = (670053, 20721944) := by decide +kernel
private theorem refit40_38_v_3 : pluckerChunk 100 29 29 10 129 12 14 cML_refit40_38_v rIL_refit40_38_v 220 26 54 670053 20721944 = (722738, 24608519) := by decide +kernel
private theorem refit40_38_v_4 : pluckerChunk 100 29 29 10 129 12 14 cML_refit40_38_v rIL_refit40_38_v 220 26 28 722738 24608519 = (722751, 24609795) := by decide +kernel
private theorem refit40_38_v_5 : pluckerChunk 100 29 29 10 129 12 14 cML_refit40_38_v rIL_refit40_38_v 220 26 2 722751 24609795 = (722751, 24609795) := by decide +kernel
private theorem refit40_38_v_6 : pluckerChunk 100 29 29 10 129 12 14 cML_refit40_38_v rIL_refit40_38_v 220 2 0 722751 24609795 = (722751, 24609795) := by decide +kernel
private theorem refit40_38_v : pluckerUGFast 100 29 29 10 129 12 = (722751, 24609795) := by
  apply pluckerUGFast_of_chunk cMF_refit40_38_v root_refit40_38_v cm_refit40_38_v rl_refit40_38_v
  rw [show 29 + 129 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, refit40_38_v_0]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, refit40_38_v_1]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, refit40_38_v_2]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, refit40_38_v_3]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, refit40_38_v_4]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, refit40_38_v_5]
  exact refit40_38_v_6
private def cML_refit40_38_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_refit40_38_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216]
private theorem cMF_refit40_38_u : cFastB 29 29 10 129 29 29 = 220 := by decide +kernel
private theorem root_refit40_38_u : Nat.sqrt 220 = 14 := by decide +kernel
private theorem cm_refit40_38_u : buildCMid 29 29 10 129 (nmin (100 + 1) 29) 0 = cML_refit40_38_u := by decide +kernel
private theorem rl_refit40_38_u : buildRInf 2 220 200 1 = rIL_refit40_38_u := by decide +kernel
private theorem refit40_38_u_0 : pluckerChunk 100 29 29 10 129 2 14 cML_refit40_38_u rIL_refit40_38_u 220 26 132 0 0 = (149043, 727678) := by decide +kernel
private theorem refit40_38_u_1 : pluckerChunk 100 29 29 10 129 2 14 cML_refit40_38_u rIL_refit40_38_u 220 26 106 149043 727678 = (561965, 6178588) := by decide +kernel
private theorem refit40_38_u_2 : pluckerChunk 100 29 29 10 129 2 14 cML_refit40_38_u rIL_refit40_38_u 220 26 80 561965 6178588 = (841387, 16380650) := by decide +kernel
private theorem refit40_38_u_3 : pluckerChunk 100 29 29 10 129 2 14 cML_refit40_38_u rIL_refit40_38_u 220 26 54 841387 16380650 = (972165, 24387452) := by decide +kernel
private theorem refit40_38_u_4 : pluckerChunk 100 29 29 10 129 2 14 cML_refit40_38_u rIL_refit40_38_u 220 26 28 972165 24387452 = (987340, 25632038) := by decide +kernel
private theorem refit40_38_u_5 : pluckerChunk 100 29 29 10 129 2 14 cML_refit40_38_u rIL_refit40_38_u 220 26 2 987340 25632038 = (987340, 25632038) := by decide +kernel
private theorem refit40_38_u_6 : pluckerChunk 100 29 29 10 129 2 14 cML_refit40_38_u rIL_refit40_38_u 220 2 0 987340 25632038 = (987340, 25632038) := by decide +kernel
private theorem refit40_38_u : pluckerUGFast 100 29 29 10 129 2 = (987340, 25632038) := by
  apply pluckerUGFast_of_chunk cMF_refit40_38_u root_refit40_38_u cm_refit40_38_u rl_refit40_38_u
  rw [show 29 + 129 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, refit40_38_u_0]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, refit40_38_u_1]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, refit40_38_u_2]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, refit40_38_u_3]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, refit40_38_u_4]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, refit40_38_u_5]
  exact refit40_38_u_6
theorem refit40_38_checked3101_3200 : proved 3101 3200 refit40_38 := by
  change skewCheck 3101 3200 392 2 ⟨73,100,29,29,10,12,89⟩ = true
  exact skewCheck_of_vals refit40_38_stats refit40_38_rank refit40_38_u refit40_38_v (by decide +kernel)

def refit40_39 : Device := ⟨⟨64,88,26,26,10,8,70⟩, 392, 2⟩
private theorem refit40_39_stats : triStatsFast 88 26 26 10 = (14212, 714527, 232738) := by decide +kernel
private theorem refit40_39_rank_0 : triRankChunk 64 26 26 10 70 19 0 = 205136 := by decide +kernel
private theorem refit40_39_rank_1 : triRankChunk 64 26 26 10 19 0 205136 = 266386 := by decide +kernel
private theorem refit40_39_rank : triRankFastB 64 88 26 26 10 = 266386 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, refit40_39_rank_0]
  exact refit40_39_rank_1
private def cML_refit40_39_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_refit40_39_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181]
private theorem cMF_refit40_39_v : cFastB 26 26 10 114 26 26 = 187 := by decide +kernel
private theorem root_refit40_39_v : Nat.sqrt 187 = 13 := by decide +kernel
private theorem cm_refit40_39_v : buildCMid 26 26 10 114 (nmin (88 + 1) 26) 0 = cML_refit40_39_v := by decide +kernel
private theorem rl_refit40_39_v : buildRInf 8 187 200 1 = rIL_refit40_39_v := by decide +kernel
private theorem refit40_39_v_0 : pluckerChunk 88 26 26 10 114 8 13 cML_refit40_39_v rIL_refit40_39_v 187 26 114 0 0 = (118143, 1287510) := by decide +kernel
private theorem refit40_39_v_1 : pluckerChunk 88 26 26 10 114 8 13 cML_refit40_39_v rIL_refit40_39_v 187 26 88 118143 1287510 = (370602, 7137332) := by decide +kernel
private theorem refit40_39_v_2 : pluckerChunk 88 26 26 10 114 8 13 cML_refit40_39_v rIL_refit40_39_v 187 26 62 370602 7137332 = (496871, 13220565) := by decide +kernel
private theorem refit40_39_v_3 : pluckerChunk 88 26 26 10 114 8 13 cML_refit40_39_v rIL_refit40_39_v 187 26 36 496871 13220565 = (514212, 14421108) := by decide +kernel
private theorem refit40_39_v_4 : pluckerChunk 88 26 26 10 114 8 13 cML_refit40_39_v rIL_refit40_39_v 187 26 10 514212 14421108 = (514212, 14421108) := by decide +kernel
private theorem refit40_39_v_5 : pluckerChunk 88 26 26 10 114 8 13 cML_refit40_39_v rIL_refit40_39_v 187 10 0 514212 14421108 = (514212, 14421108) := by decide +kernel
private theorem refit40_39_v : pluckerUGFast 88 26 26 10 114 8 = (514212, 14421108) := by
  apply pluckerUGFast_of_chunk cMF_refit40_39_v root_refit40_39_v cm_refit40_39_v rl_refit40_39_v
  rw [show 26 + 114 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, refit40_39_v_0]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, refit40_39_v_1]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, refit40_39_v_2]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, refit40_39_v_3]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, refit40_39_v_4]
  exact refit40_39_v_5
private def cML_refit40_39_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_refit40_39_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem cMF_refit40_39_u : cFastB 26 26 10 114 26 26 = 187 := by decide +kernel
private theorem root_refit40_39_u : Nat.sqrt 187 = 13 := by decide +kernel
private theorem cm_refit40_39_u : buildCMid 26 26 10 114 (nmin (88 + 1) 26) 0 = cML_refit40_39_u := by decide +kernel
private theorem rl_refit40_39_u : buildRInf 2 187 200 1 = rIL_refit40_39_u := by decide +kernel
private theorem refit40_39_u_0 : pluckerChunk 88 26 26 10 114 2 13 cML_refit40_39_u rIL_refit40_39_u 187 26 114 0 0 = (128451, 627802) := by decide +kernel
private theorem refit40_39_u_1 : pluckerChunk 88 26 26 10 114 2 13 cML_refit40_39_u rIL_refit40_39_u 187 26 88 128451 627802 = (422536, 4997733) := by decide +kernel
private theorem refit40_39_u_2 : pluckerChunk 88 26 26 10 114 2 13 cML_refit40_39_u rIL_refit40_39_u 187 26 62 422536 4997733 = (594539, 11709516) := by decide +kernel
private theorem refit40_39_u_3 : pluckerChunk 88 26 26 10 114 2 13 cML_refit40_39_u rIL_refit40_39_u 187 26 36 594539 11709516 = (644311, 14790433) := by decide +kernel
private theorem refit40_39_u_4 : pluckerChunk 88 26 26 10 114 2 13 cML_refit40_39_u rIL_refit40_39_u 187 26 10 644311 14790433 = (644580, 14812644) := by decide +kernel
private theorem refit40_39_u_5 : pluckerChunk 88 26 26 10 114 2 13 cML_refit40_39_u rIL_refit40_39_u 187 10 0 644580 14812644 = (644580, 14812644) := by decide +kernel
private theorem refit40_39_u : pluckerUGFast 88 26 26 10 114 2 = (644580, 14812644) := by
  apply pluckerUGFast_of_chunk cMF_refit40_39_u root_refit40_39_u cm_refit40_39_u rl_refit40_39_u
  rw [show 26 + 114 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, refit40_39_u_0]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, refit40_39_u_1]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, refit40_39_u_2]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, refit40_39_u_3]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, refit40_39_u_4]
  exact refit40_39_u_5
theorem refit40_39_checked3101_3200 : proved 3101 3200 refit40_39 := by
  change skewCheck 3101 3200 392 2 ⟨64,88,26,26,10,8,70⟩ = true
  exact skewCheck_of_vals refit40_39_stats refit40_39_rank refit40_39_u refit40_39_v (by decide +kernel)

def refit40_40 : Device := ⟨⟨56,76,23,23,9,6,64⟩, 130, 0⟩
private theorem refit40_40_stats : triStatsFast 76 23 23 9 = (9825, 427825, 142355) := by decide +kernel
private theorem refit40_40_rank_0 : triRankChunk 56 23 23 9 70 7 0 = 159270 := by decide +kernel
private theorem refit40_40_rank_1 : triRankChunk 56 23 23 9 7 0 159270 = 163596 := by decide +kernel
private theorem refit40_40_rank : triRankFastB 56 76 23 23 9 = 163596 := by
  apply triRankFastB_of_chunk
  rw [show 76 + 1 = 70 + 7 by decide, triRankChunk_add, Nat.zero_add, refit40_40_rank_0]
  exact refit40_40_rank_1
private def cML_refit40_40_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_refit40_40_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147]
private theorem cMF_refit40_40_v : cFastB 23 23 9 99 23 23 = 150 := by decide +kernel
private theorem root_refit40_40_v : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_refit40_40_v : buildCMid 23 23 9 99 (nmin (76 + 1) 23) 0 = cML_refit40_40_v := by decide +kernel
private theorem rl_refit40_40_v : buildRInf 6 150 200 1 = rIL_refit40_40_v := by decide +kernel
private theorem refit40_40_v_0 : pluckerChunk 76 23 23 9 99 6 12 cML_refit40_40_v rIL_refit40_40_v 150 26 96 0 0 = (97980, 892137) := by decide +kernel
private theorem refit40_40_v_1 : pluckerChunk 76 23 23 9 99 6 12 cML_refit40_40_v rIL_refit40_40_v 150 26 70 97980 892137 = (258214, 4608637) := by decide +kernel
private theorem refit40_40_v_2 : pluckerChunk 76 23 23 9 99 6 12 cML_refit40_40_v rIL_refit40_40_v 150 26 44 258214 4608637 = (317386, 7395067) := by decide +kernel
private theorem refit40_40_v_3 : pluckerChunk 76 23 23 9 99 6 12 cML_refit40_40_v rIL_refit40_40_v 150 26 18 317386 7395067 = (318624, 7478421) := by decide +kernel
private theorem refit40_40_v_4 : pluckerChunk 76 23 23 9 99 6 12 cML_refit40_40_v rIL_refit40_40_v 150 18 0 318624 7478421 = (318624, 7478421) := by decide +kernel
private theorem refit40_40_v : pluckerUGFast 76 23 23 9 99 6 = (318624, 7478421) := by
  apply pluckerUGFast_of_chunk cMF_refit40_40_v root_refit40_40_v cm_refit40_40_v rl_refit40_40_v
  rw [show 23 + 99 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, refit40_40_v_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, refit40_40_v_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, refit40_40_v_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, refit40_40_v_3]
  exact refit40_40_v_4
private def cML_refit40_40_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_refit40_40_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144]
private theorem cMF_refit40_40_u : cFastB 23 23 9 99 23 23 = 150 := by decide +kernel
private theorem root_refit40_40_u : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_refit40_40_u : buildCMid 23 23 9 99 (nmin (76 + 1) 23) 0 = cML_refit40_40_u := by decide +kernel
private theorem rl_refit40_40_u : buildRInf 0 150 200 1 = rIL_refit40_40_u := by decide +kernel
private theorem refit40_40_u_0 : pluckerChunk 76 23 23 9 99 0 12 cML_refit40_40_u rIL_refit40_40_u 150 26 96 0 0 = (108230, 320024) := by decide +kernel
private theorem refit40_40_u_1 : pluckerChunk 76 23 23 9 99 0 12 cML_refit40_40_u rIL_refit40_40_u 150 26 70 108230 320024 = (308757, 2981178) := by decide +kernel
private theorem refit40_40_u_2 : pluckerChunk 76 23 23 9 99 0 12 cML_refit40_40_u rIL_refit40_40_u 150 26 44 308757 2981178 = (411536, 6772381) := by decide +kernel
private theorem refit40_40_u_3 : pluckerChunk 76 23 23 9 99 0 12 cML_refit40_40_u rIL_refit40_40_u 150 26 18 411536 6772381 = (427387, 7685005) := by decide +kernel
private theorem refit40_40_u_4 : pluckerChunk 76 23 23 9 99 0 12 cML_refit40_40_u rIL_refit40_40_u 150 18 0 427387 7685005 = (427387, 7685005) := by decide +kernel
private theorem refit40_40_u : pluckerUGFast 76 23 23 9 99 0 = (427387, 7685005) := by
  apply pluckerUGFast_of_chunk cMF_refit40_40_u root_refit40_40_u cm_refit40_40_u rl_refit40_40_u
  rw [show 23 + 99 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, refit40_40_u_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, refit40_40_u_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, refit40_40_u_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, refit40_40_u_3]
  exact refit40_40_u_4
theorem refit40_40_checked3101_3200 : proved 3101 3200 refit40_40 := by
  change skewCheck 3101 3200 130 0 ⟨56,76,23,23,9,6,64⟩ = true
  exact skewCheck_of_vals refit40_40_stats refit40_40_rank refit40_40_u refit40_40_v (by decide +kernel)

def refit40_41 : Device := ⟨⟨50,68,20,20,7,6,88⟩, 130, 0⟩
private theorem refit40_41_stats : triStatsFast 68 20 20 7 = (6608, 256508, 81844) := by decide +kernel
private theorem refit40_41_rank_0 : triRankChunk 50 20 20 7 69 0 0 = 98699 := by decide +kernel
private theorem refit40_41_rank : triRankFastB 50 68 20 20 7 = 98699 := by
  apply triRankFastB_of_chunk
  exact refit40_41_rank_0
private def cML_refit40_41_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_refit40_41_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106]
private theorem cMF_refit40_41_v : cFastB 20 20 7 88 20 20 = 112 := by decide +kernel
private theorem root_refit40_41_v : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_refit40_41_v : buildCMid 20 20 7 88 (nmin (68 + 1) 20) 0 = cML_refit40_41_v := by decide +kernel
private theorem rl_refit40_41_v : buildRInf 6 112 200 1 = rIL_refit40_41_v := by decide +kernel
private theorem refit40_41_v_0 : pluckerChunk 68 20 20 7 88 6 10 cML_refit40_41_v rIL_refit40_41_v 112 26 82 0 0 = (75332, 738886) := by decide +kernel
private theorem refit40_41_v_1 : pluckerChunk 68 20 20 7 88 6 10 cML_refit40_41_v rIL_refit40_41_v 112 26 56 75332 738886 = (167060, 3113440) := by decide +kernel
private theorem refit40_41_v_2 : pluckerChunk 68 20 20 7 88 6 10 cML_refit40_41_v rIL_refit40_41_v 112 26 30 167060 3113440 = (186807, 4053063) := by decide +kernel
private theorem refit40_41_v_3 : pluckerChunk 68 20 20 7 88 6 10 cML_refit40_41_v rIL_refit40_41_v 112 26 4 186807 4053063 = (186807, 4053063) := by decide +kernel
private theorem refit40_41_v_4 : pluckerChunk 68 20 20 7 88 6 10 cML_refit40_41_v rIL_refit40_41_v 112 4 0 186807 4053063 = (186807, 4053063) := by decide +kernel
private theorem refit40_41_v : pluckerUGFast 68 20 20 7 88 6 = (186807, 4053063) := by
  apply pluckerUGFast_of_chunk cMF_refit40_41_v root_refit40_41_v cm_refit40_41_v rl_refit40_41_v
  rw [show 20 + 88 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, refit40_41_v_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, refit40_41_v_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, refit40_41_v_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, refit40_41_v_3]
  exact refit40_41_v_4
private def cML_refit40_41_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_refit40_41_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem cMF_refit40_41_u : cFastB 20 20 7 88 20 20 = 112 := by decide +kernel
private theorem root_refit40_41_u : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_refit40_41_u : buildCMid 20 20 7 88 (nmin (68 + 1) 20) 0 = cML_refit40_41_u := by decide +kernel
private theorem rl_refit40_41_u : buildRInf 0 112 200 1 = rIL_refit40_41_u := by decide +kernel
private theorem refit40_41_u_0 : pluckerChunk 68 20 20 7 88 0 10 cML_refit40_41_u rIL_refit40_41_u 112 26 82 0 0 = (85102, 279443) := by decide +kernel
private theorem refit40_41_u_1 : pluckerChunk 68 20 20 7 88 0 10 cML_refit40_41_u rIL_refit40_41_u 112 26 56 85102 279443 = (206882, 2223403) := by decide +kernel
private theorem refit40_41_u_2 : pluckerChunk 68 20 20 7 88 0 10 cML_refit40_41_u rIL_refit40_41_u 112 26 30 206882 2223403 = (254159, 4084657) := by decide +kernel
private theorem refit40_41_u_3 : pluckerChunk 68 20 20 7 88 0 10 cML_refit40_41_u rIL_refit40_41_u 112 26 4 254159 4084657 = (255789, 4180227) := by decide +kernel
private theorem refit40_41_u_4 : pluckerChunk 68 20 20 7 88 0 10 cML_refit40_41_u rIL_refit40_41_u 112 4 0 255789 4180227 = (255789, 4180227) := by decide +kernel
private theorem refit40_41_u : pluckerUGFast 68 20 20 7 88 0 = (255789, 4180227) := by
  apply pluckerUGFast_of_chunk cMF_refit40_41_u root_refit40_41_u cm_refit40_41_u rl_refit40_41_u
  rw [show 20 + 88 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, refit40_41_u_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, refit40_41_u_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, refit40_41_u_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, refit40_41_u_3]
  exact refit40_41_u_4
theorem refit40_41_checked3101_3200 : proved 3101 3200 refit40_41 := by
  change skewCheck 3101 3200 130 0 ⟨50,68,20,20,7,6,88⟩ = true
  exact skewCheck_of_vals refit40_41_stats refit40_41_rank refit40_41_u refit40_41_v (by decide +kernel)

def refit40_42 : Device := ⟨⟨43,59,17,17,6,2,56⟩, 130, 0⟩
private theorem refit40_42_stats : triStatsFast 59 17 17 6 = (4326, 145334, 45528) := by decide +kernel
private theorem refit40_42_rank_0 : triRankChunk 43 17 17 6 60 0 0 = 55258 := by decide +kernel
private theorem refit40_42_rank : triRankFastB 43 59 17 17 6 = 55258 := by
  apply triRankFastB_of_chunk
  exact refit40_42_rank_0
private def cML_refit40_42_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_refit40_42_v : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem cMF_refit40_42_v : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_refit40_42_v : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_refit40_42_v : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_refit40_42_v := by decide +kernel
private theorem rl_refit40_42_v : buildRInf 2 84 200 1 = rIL_refit40_42_v := by decide +kernel
private theorem refit40_42_v_0 : pluckerChunk 59 17 17 6 76 2 9 cML_refit40_42_v rIL_refit40_42_v 84 26 67 0 0 = (58836, 366903) := by decide +kernel
private theorem refit40_42_v_1 : pluckerChunk 59 17 17 6 76 2 9 cML_refit40_42_v rIL_refit40_42_v 84 26 41 58836 366903 = (117409, 1692228) := by decide +kernel
private theorem refit40_42_v_2 : pluckerChunk 59 17 17 6 76 2 9 cML_refit40_42_v rIL_refit40_42_v 84 26 15 117409 1692228 = (125992, 2061644) := by decide +kernel
private theorem refit40_42_v_3 : pluckerChunk 59 17 17 6 76 2 9 cML_refit40_42_v rIL_refit40_42_v 84 15 0 125992 2061644 = (125992, 2061644) := by decide +kernel
private theorem refit40_42_v : pluckerUGFast 59 17 17 6 76 2 = (125992, 2061644) := by
  apply pluckerUGFast_of_chunk cMF_refit40_42_v root_refit40_42_v cm_refit40_42_v rl_refit40_42_v
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refit40_42_v_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refit40_42_v_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refit40_42_v_2]
  exact refit40_42_v_3
private def cML_refit40_42_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_refit40_42_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_refit40_42_u : cFastB 17 17 6 76 17 17 = 84 := by decide +kernel
private theorem root_refit40_42_u : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_refit40_42_u : buildCMid 17 17 6 76 (nmin (59 + 1) 17) 0 = cML_refit40_42_u := by decide +kernel
private theorem rl_refit40_42_u : buildRInf 0 84 200 1 = rIL_refit40_42_u := by decide +kernel
private theorem refit40_42_u_0 : pluckerChunk 59 17 17 6 76 0 9 cML_refit40_42_u rIL_refit40_42_u 84 26 67 0 0 = (62104, 232448) := by decide +kernel
private theorem refit40_42_u_1 : pluckerChunk 59 17 17 6 76 0 9 cML_refit40_42_u rIL_refit40_42_u 84 26 41 62104 232448 = (130234, 1492977) := by decide +kernel
private theorem refit40_42_u_2 : pluckerChunk 59 17 17 6 76 0 9 cML_refit40_42_u rIL_refit40_42_u 84 26 15 130234 1492977 = (144994, 2080789) := by decide +kernel
private theorem refit40_42_u_3 : pluckerChunk 59 17 17 6 76 0 9 cML_refit40_42_u rIL_refit40_42_u 84 15 0 144994 2080789 = (144994, 2080789) := by decide +kernel
private theorem refit40_42_u : pluckerUGFast 59 17 17 6 76 0 = (144994, 2080789) := by
  apply pluckerUGFast_of_chunk cMF_refit40_42_u root_refit40_42_u cm_refit40_42_u rl_refit40_42_u
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refit40_42_u_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refit40_42_u_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refit40_42_u_2]
  exact refit40_42_u_3
theorem refit40_42_checked3101_3200 : proved 3101 3200 refit40_42 := by
  change skewCheck 3101 3200 130 0 ⟨43,59,17,17,6,2,56⟩ = true
  exact skewCheck_of_vals refit40_42_stats refit40_42_rank refit40_42_u refit40_42_v (by decide +kernel)


end Koala7039.Projection.Cases
