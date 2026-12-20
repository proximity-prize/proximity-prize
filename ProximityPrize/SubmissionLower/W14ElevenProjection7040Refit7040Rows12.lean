import ProximityPrize.SubmissionLower.W14ElevenProjection7040Refit7040Rows11
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refit40_78 : Device := ⟨⟨64,88,26,26,10,8,89⟩, 182, 2⟩
private theorem refit40_78_stats : triStatsFast 88 26 26 10 = (14212, 714527, 232738) := by decide +kernel
private theorem refit40_78_rank_0 : triRankChunk 64 26 26 10 70 19 0 = 205136 := by decide +kernel
private theorem refit40_78_rank_1 : triRankChunk 64 26 26 10 19 0 205136 = 266386 := by decide +kernel
private theorem refit40_78_rank : triRankFastB 64 88 26 26 10 = 266386 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, refit40_78_rank_0]
  exact refit40_78_rank_1
private def cML_refit40_78_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_refit40_78_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181]
private theorem cMF_refit40_78_v : cFastB 26 26 10 114 26 26 = 187 := by decide +kernel
private theorem root_refit40_78_v : Nat.sqrt 187 = 13 := by decide +kernel
private theorem cm_refit40_78_v : buildCMid 26 26 10 114 (nmin (88 + 1) 26) 0 = cML_refit40_78_v := by decide +kernel
private theorem rl_refit40_78_v : buildRInf 8 187 200 1 = rIL_refit40_78_v := by decide +kernel
private theorem refit40_78_v_0 : pluckerChunk 88 26 26 10 114 8 13 cML_refit40_78_v rIL_refit40_78_v 187 26 114 0 0 = (118143, 1287510) := by decide +kernel
private theorem refit40_78_v_1 : pluckerChunk 88 26 26 10 114 8 13 cML_refit40_78_v rIL_refit40_78_v 187 26 88 118143 1287510 = (370602, 7137332) := by decide +kernel
private theorem refit40_78_v_2 : pluckerChunk 88 26 26 10 114 8 13 cML_refit40_78_v rIL_refit40_78_v 187 26 62 370602 7137332 = (496871, 13220565) := by decide +kernel
private theorem refit40_78_v_3 : pluckerChunk 88 26 26 10 114 8 13 cML_refit40_78_v rIL_refit40_78_v 187 26 36 496871 13220565 = (514212, 14421108) := by decide +kernel
private theorem refit40_78_v_4 : pluckerChunk 88 26 26 10 114 8 13 cML_refit40_78_v rIL_refit40_78_v 187 26 10 514212 14421108 = (514212, 14421108) := by decide +kernel
private theorem refit40_78_v_5 : pluckerChunk 88 26 26 10 114 8 13 cML_refit40_78_v rIL_refit40_78_v 187 10 0 514212 14421108 = (514212, 14421108) := by decide +kernel
private theorem refit40_78_v : pluckerUGFast 88 26 26 10 114 8 = (514212, 14421108) := by
  apply pluckerUGFast_of_chunk cMF_refit40_78_v root_refit40_78_v cm_refit40_78_v rl_refit40_78_v
  rw [show 26 + 114 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, refit40_78_v_0]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, refit40_78_v_1]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, refit40_78_v_2]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, refit40_78_v_3]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, refit40_78_v_4]
  exact refit40_78_v_5
private def cML_refit40_78_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_refit40_78_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem cMF_refit40_78_u : cFastB 26 26 10 114 26 26 = 187 := by decide +kernel
private theorem root_refit40_78_u : Nat.sqrt 187 = 13 := by decide +kernel
private theorem cm_refit40_78_u : buildCMid 26 26 10 114 (nmin (88 + 1) 26) 0 = cML_refit40_78_u := by decide +kernel
private theorem rl_refit40_78_u : buildRInf 2 187 200 1 = rIL_refit40_78_u := by decide +kernel
private theorem refit40_78_u_0 : pluckerChunk 88 26 26 10 114 2 13 cML_refit40_78_u rIL_refit40_78_u 187 26 114 0 0 = (128451, 627802) := by decide +kernel
private theorem refit40_78_u_1 : pluckerChunk 88 26 26 10 114 2 13 cML_refit40_78_u rIL_refit40_78_u 187 26 88 128451 627802 = (422536, 4997733) := by decide +kernel
private theorem refit40_78_u_2 : pluckerChunk 88 26 26 10 114 2 13 cML_refit40_78_u rIL_refit40_78_u 187 26 62 422536 4997733 = (594539, 11709516) := by decide +kernel
private theorem refit40_78_u_3 : pluckerChunk 88 26 26 10 114 2 13 cML_refit40_78_u rIL_refit40_78_u 187 26 36 594539 11709516 = (644311, 14790433) := by decide +kernel
private theorem refit40_78_u_4 : pluckerChunk 88 26 26 10 114 2 13 cML_refit40_78_u rIL_refit40_78_u 187 26 10 644311 14790433 = (644580, 14812644) := by decide +kernel
private theorem refit40_78_u_5 : pluckerChunk 88 26 26 10 114 2 13 cML_refit40_78_u rIL_refit40_78_u 187 10 0 644580 14812644 = (644580, 14812644) := by decide +kernel
private theorem refit40_78_u : pluckerUGFast 88 26 26 10 114 2 = (644580, 14812644) := by
  apply pluckerUGFast_of_chunk cMF_refit40_78_u root_refit40_78_u cm_refit40_78_u rl_refit40_78_u
  rw [show 26 + 114 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, refit40_78_u_0]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, refit40_78_u_1]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, refit40_78_u_2]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, refit40_78_u_3]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, refit40_78_u_4]
  exact refit40_78_u_5
theorem refit40_78_checked3101_3200 : proved 3101 3200 refit40_78 := by
  change skewCheck 3101 3200 182 2 ⟨64,88,26,26,10,8,89⟩ = true
  exact skewCheck_of_vals refit40_78_stats refit40_78_rank refit40_78_u refit40_78_v (by decide +kernel)

def refit40_79 : Device := ⟨⟨55,75,22,22,8,6,102⟩, 182, 2⟩
private theorem refit40_79_stats : triStatsFast 75 22 22 8 = (8775, 375615, 120405) := by decide +kernel
private theorem refit40_79_rank_0 : triRankChunk 55 22 22 8 70 6 0 = 140589 := by decide +kernel
private theorem refit40_79_rank_1 : triRankChunk 55 22 22 8 6 0 140589 = 143459 := by decide +kernel
private theorem refit40_79_rank : triRankFastB 55 75 22 22 8 = 143459 := by
  apply triRankFastB_of_chunk
  rw [show 75 + 1 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, refit40_79_rank_0]
  exact refit40_79_rank_1
private def cML_refit40_79_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_refit40_79_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133]
private theorem cMF_refit40_79_v : cFastB 22 22 8 97 22 22 = 135 := by decide +kernel
private theorem root_refit40_79_v : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_refit40_79_v : buildCMid 22 22 8 97 (nmin (75 + 1) 22) 0 = cML_refit40_79_v := by decide +kernel
private theorem rl_refit40_79_v : buildRInf 6 135 200 1 = rIL_refit40_79_v := by decide +kernel
private theorem refit40_79_v_0 : pluckerChunk 75 22 22 8 97 6 11 cML_refit40_79_v rIL_refit40_79_v 135 26 93 0 0 = (92794, 865180) := by decide +kernel
private theorem refit40_79_v_1 : pluckerChunk 75 22 22 8 97 6 11 cML_refit40_79_v rIL_refit40_79_v 135 26 67 92794 865180 = (231365, 4225401) := by decide +kernel
private theorem refit40_79_v_2 : pluckerChunk 75 22 22 8 97 6 11 cML_refit40_79_v rIL_refit40_79_v 135 26 41 231365 4225401 = (279107, 6511465) := by decide +kernel
private theorem refit40_79_v_3 : pluckerChunk 75 22 22 8 97 6 11 cML_refit40_79_v rIL_refit40_79_v 135 26 15 279107 6511465 = (279615, 6546203) := by decide +kernel
private theorem refit40_79_v_4 : pluckerChunk 75 22 22 8 97 6 11 cML_refit40_79_v rIL_refit40_79_v 135 15 0 279615 6546203 = (279615, 6546203) := by decide +kernel
private theorem refit40_79_v : pluckerUGFast 75 22 22 8 97 6 = (279615, 6546203) := by
  apply pluckerUGFast_of_chunk cMF_refit40_79_v root_refit40_79_v cm_refit40_79_v rl_refit40_79_v
  rw [show 22 + 97 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, refit40_79_v_0]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refit40_79_v_1]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refit40_79_v_2]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refit40_79_v_3]
  exact refit40_79_v_4
private def cML_refit40_79_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_refit40_79_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_refit40_79_u : cFastB 22 22 8 97 22 22 = 135 := by decide +kernel
private theorem root_refit40_79_u : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_refit40_79_u : buildCMid 22 22 8 97 (nmin (75 + 1) 22) 0 = cML_refit40_79_u := by decide +kernel
private theorem rl_refit40_79_u : buildRInf 2 135 200 1 = rIL_refit40_79_u := by decide +kernel
private theorem refit40_79_u_0 : pluckerChunk 75 22 22 8 97 2 11 cML_refit40_79_u rIL_refit40_79_u 135 26 93 0 0 = (99443, 516356) := by decide +kernel
private theorem refit40_79_u_1 : pluckerChunk 75 22 22 8 97 2 11 cML_refit40_79_u rIL_refit40_79_u 135 26 67 99443 516356 = (259501, 3443362) := by decide +kernel
private theorem refit40_79_u_2 : pluckerChunk 75 22 22 8 97 2 11 cML_refit40_79_u rIL_refit40_79_u 135 26 41 259501 3443362 = (329050, 6392073) := by decide +kernel
private theorem refit40_79_u_3 : pluckerChunk 75 22 22 8 97 2 11 cML_refit40_79_u rIL_refit40_79_u 135 26 15 329050 6392073 = (333726, 6682702) := by decide +kernel
private theorem refit40_79_u_4 : pluckerChunk 75 22 22 8 97 2 11 cML_refit40_79_u rIL_refit40_79_u 135 15 0 333726 6682702 = (333726, 6682702) := by decide +kernel
private theorem refit40_79_u : pluckerUGFast 75 22 22 8 97 2 = (333726, 6682702) := by
  apply pluckerUGFast_of_chunk cMF_refit40_79_u root_refit40_79_u cm_refit40_79_u rl_refit40_79_u
  rw [show 22 + 97 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, refit40_79_u_0]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, refit40_79_u_1]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, refit40_79_u_2]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, refit40_79_u_3]
  exact refit40_79_u_4
theorem refit40_79_checked3101_3200 : proved 3101 3200 refit40_79 := by
  change skewCheck 3101 3200 182 2 ⟨55,75,22,22,8,6,102⟩ = true
  exact skewCheck_of_vals refit40_79_stats refit40_79_rank refit40_79_u refit40_79_v (by decide +kernel)

def refit40_80 : Device := ⟨⟨50,68,20,20,7,2,65⟩, 182, 2⟩
private theorem refit40_80_stats : triStatsFast 68 20 20 7 = (6608, 256508, 81844) := by decide +kernel
private theorem refit40_80_rank_0 : triRankChunk 50 20 20 7 69 0 0 = 98699 := by decide +kernel
private theorem refit40_80_rank : triRankFastB 50 68 20 20 7 = 98699 := by
  apply triRankFastB_of_chunk
  exact refit40_80_rank_0
private def cML_refit40_80_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 91, 97, 102, 106, 109, 111]
private def rIL_refit40_80_v : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem cMF_refit40_80_v : cFastB 20 20 7 88 20 20 = 112 := by decide +kernel
private theorem root_refit40_80_v : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_refit40_80_v : buildCMid 20 20 7 88 (nmin (68 + 1) 20) 0 = cML_refit40_80_v := by decide +kernel
private theorem rl_refit40_80_v : buildRInf 2 112 200 1 = rIL_refit40_80_v := by decide +kernel
private theorem refit40_80_v_0 : pluckerChunk 68 20 20 7 88 2 10 cML_refit40_80_v rIL_refit40_80_v 112 26 82 0 0 = (81718, 452684) := by decide +kernel
private theorem refit40_80_v_1 : pluckerChunk 68 20 20 7 88 2 10 cML_refit40_80_v rIL_refit40_80_v 112 26 56 81718 452684 = (190822, 2646261) := by decide +kernel
private theorem refit40_80_v_2 : pluckerChunk 68 20 20 7 88 2 10 cML_refit40_80_v rIL_refit40_80_v 112 26 30 190822 2646261 = (225354, 4135402) := by decide +kernel
private theorem refit40_80_v_3 : pluckerChunk 68 20 20 7 88 2 10 cML_refit40_80_v rIL_refit40_80_v 112 26 4 225354 4135402 = (225563, 4148580) := by decide +kernel
private theorem refit40_80_v_4 : pluckerChunk 68 20 20 7 88 2 10 cML_refit40_80_v rIL_refit40_80_v 112 4 0 225563 4148580 = (225563, 4148580) := by decide +kernel
private theorem refit40_80_v : pluckerUGFast 68 20 20 7 88 2 = (225563, 4148580) := by
  apply pluckerUGFast_of_chunk cMF_refit40_80_v root_refit40_80_v cm_refit40_80_v rl_refit40_80_v
  rw [show 20 + 88 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, refit40_80_v_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, refit40_80_v_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, refit40_80_v_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, refit40_80_v_3]
  exact refit40_80_v_4
theorem refit40_80_checked3101_3200 : proved 3101 3200 refit40_80 := by
  change skewCheck 3101 3200 182 2 ⟨50,68,20,20,7,2,65⟩ = true
  exact skewCheck_of_vals refit40_80_stats refit40_80_rank refit40_80_v refit40_80_v (by decide +kernel)

def refit40_81 : Device := ⟨⟨45,62,17,17,6,2,92⟩, 182, 2⟩
private theorem refit40_81_stats : triStatsFast 62 17 17 6 = (4578, 160706, 48258) := by decide +kernel
private theorem refit40_81_rank_0 : triRankChunk 45 17 17 6 63 0 0 = 61306 := by decide +kernel
private theorem refit40_81_rank : triRankFastB 45 62 17 17 6 = 61306 := by
  apply triRankFastB_of_chunk
  exact refit40_81_rank_0
private def cML_refit40_81_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_refit40_81_v : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem cMF_refit40_81_v : cFastB 17 17 6 79 17 17 = 84 := by decide +kernel
private theorem root_refit40_81_v : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_refit40_81_v : buildCMid 17 17 6 79 (nmin (62 + 1) 17) 0 = cML_refit40_81_v := by decide +kernel
private theorem rl_refit40_81_v : buildRInf 2 84 200 1 = rIL_refit40_81_v := by decide +kernel
private theorem refit40_81_v_0 : pluckerChunk 62 17 17 6 79 2 9 cML_refit40_81_v rIL_refit40_81_v 84 26 70 0 0 = (62658, 391239) := by decide +kernel
private theorem refit40_81_v_1 : pluckerChunk 62 17 17 6 79 2 9 cML_refit40_81_v rIL_refit40_81_v 84 26 44 62658 391239 = (127783, 1878273) := by decide +kernel
private theorem refit40_81_v_2 : pluckerChunk 62 17 17 6 79 2 9 cML_refit40_81_v rIL_refit40_81_v 84 26 18 127783 1878273 = (140227, 2424815) := by decide +kernel
private theorem refit40_81_v_3 : pluckerChunk 62 17 17 6 79 2 9 cML_refit40_81_v rIL_refit40_81_v 84 18 0 140227 2424815 = (140227, 2424815) := by decide +kernel
private theorem refit40_81_v : pluckerUGFast 62 17 17 6 79 2 = (140227, 2424815) := by
  apply pluckerUGFast_of_chunk cMF_refit40_81_v root_refit40_81_v cm_refit40_81_v rl_refit40_81_v
  rw [show 17 + 79 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, refit40_81_v_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, refit40_81_v_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, refit40_81_v_2]
  exact refit40_81_v_3
theorem refit40_81_checked3101_3200 : proved 3101 3200 refit40_81 := by
  change skewCheck 3101 3200 182 2 ⟨45,62,17,17,6,2,92⟩ = true
  exact skewCheck_of_vals refit40_81_stats refit40_81_rank refit40_81_v refit40_81_v (by decide +kernel)

def refit40_82 : Device := ⟨⟨40,54,16,16,6,1,79⟩, 182, 2⟩
private theorem refit40_82_stats : triStatsFast 54 16 16 6 = (3619, 111650, 36099) := by decide +kernel
private theorem refit40_82_rank_0 : triRankChunk 40 16 16 6 55 0 0 = 43770 := by decide +kernel
private theorem refit40_82_rank : triRankFastB 40 54 16 16 6 = 43770 := by
  apply triRankFastB_of_chunk
  exact refit40_82_rank_0
private def cML_refit40_82_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_refit40_82_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_refit40_82_v : cFastB 16 16 6 70 16 16 = 77 := by decide +kernel
private theorem root_refit40_82_v : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_refit40_82_v : buildCMid 16 16 6 70 (nmin (54 + 1) 16) 0 = cML_refit40_82_v := by decide +kernel
private theorem rl_refit40_82_v : buildRInf 1 77 200 1 = rIL_refit40_82_v := by decide +kernel
private theorem refit40_82_v_0 : pluckerChunk 54 16 16 6 70 1 8 cML_refit40_82_v rIL_refit40_82_v 77 26 60 0 0 = (51484, 268892) := by decide +kernel
private theorem refit40_82_v_1 : pluckerChunk 54 16 16 6 70 1 8 cML_refit40_82_v rIL_refit40_82_v 77 26 34 51484 268892 = (98162, 1261116) := by decide +kernel
private theorem refit40_82_v_2 : pluckerChunk 54 16 16 6 70 1 8 cML_refit40_82_v rIL_refit40_82_v 77 26 8 98162 1261116 = (102817, 1451437) := by decide +kernel
private theorem refit40_82_v_3 : pluckerChunk 54 16 16 6 70 1 8 cML_refit40_82_v rIL_refit40_82_v 77 8 0 102817 1451437 = (102817, 1451437) := by decide +kernel
private theorem refit40_82_v : pluckerUGFast 54 16 16 6 70 1 = (102817, 1451437) := by
  apply pluckerUGFast_of_chunk cMF_refit40_82_v root_refit40_82_v cm_refit40_82_v rl_refit40_82_v
  rw [show 16 + 70 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, refit40_82_v_0]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, refit40_82_v_1]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, refit40_82_v_2]
  exact refit40_82_v_3
private def cML_refit40_82_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_refit40_82_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72]
private theorem cMF_refit40_82_u : cFastB 16 16 6 70 16 16 = 77 := by decide +kernel
private theorem root_refit40_82_u : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_refit40_82_u : buildCMid 16 16 6 70 (nmin (54 + 1) 16) 0 = cML_refit40_82_u := by decide +kernel
private theorem rl_refit40_82_u : buildRInf 2 77 200 1 = rIL_refit40_82_u := by decide +kernel
private theorem refit40_82_u_0 : pluckerChunk 54 16 16 6 70 2 8 cML_refit40_82_u rIL_refit40_82_u 77 26 60 0 0 = (49906, 323344) := by decide +kernel
private theorem refit40_82_u_1 : pluckerChunk 54 16 16 6 70 2 8 cML_refit40_82_u rIL_refit40_82_u 77 26 34 49906 323344 = (92663, 1308822) := by decide +kernel
private theorem refit40_82_u_2 : pluckerChunk 54 16 16 6 70 2 8 cML_refit40_82_u rIL_refit40_82_u 77 26 8 92663 1308822 = (95812, 1442401) := by decide +kernel
private theorem refit40_82_u_3 : pluckerChunk 54 16 16 6 70 2 8 cML_refit40_82_u rIL_refit40_82_u 77 8 0 95812 1442401 = (95812, 1442401) := by decide +kernel
private theorem refit40_82_u : pluckerUGFast 54 16 16 6 70 2 = (95812, 1442401) := by
  apply pluckerUGFast_of_chunk cMF_refit40_82_u root_refit40_82_u cm_refit40_82_u rl_refit40_82_u
  rw [show 16 + 70 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, refit40_82_u_0]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, refit40_82_u_1]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, refit40_82_u_2]
  exact refit40_82_u_3
theorem refit40_82_checked3101_3200 : proved 3101 3200 refit40_82 := by
  change skewCheck 3101 3200 182 2 ⟨40,54,16,16,6,1,79⟩ = true
  exact skewCheck_of_vals refit40_82_stats refit40_82_rank refit40_82_u refit40_82_v (by decide +kernel)

def refit40_83 : Device := ⟨⟨41,56,16,16,5,1,100⟩, 182, 2⟩
private theorem refit40_83_stats : triStatsFast 56 16 16 5 = (3528, 112362, 34261) := by decide +kernel
private theorem refit40_83_rank_0 : triRankChunk 41 16 16 5 57 0 0 = 43377 := by decide +kernel
private theorem refit40_83_rank : triRankFastB 41 56 16 16 5 = 43377 := by
  apply triRankFastB_of_chunk
  exact refit40_83_rank_0
private def cML_refit40_83_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 62, 66, 69, 71]
private def rIL_refit40_83_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_refit40_83_v : cFastB 16 16 5 72 16 16 = 72 := by decide +kernel
private theorem root_refit40_83_v : Nat.sqrt 72 = 8 := by decide +kernel
private theorem cm_refit40_83_v : buildCMid 16 16 5 72 (nmin (56 + 1) 16) 0 = cML_refit40_83_v := by decide +kernel
private theorem rl_refit40_83_v : buildRInf 1 72 200 1 = rIL_refit40_83_v := by decide +kernel
private theorem refit40_83_v_0 : pluckerChunk 56 16 16 5 72 1 8 cML_refit40_83_v rIL_refit40_83_v 72 26 62 0 0 = (51084, 275547) := by decide +kernel
private theorem refit40_83_v_1 : pluckerChunk 56 16 16 5 72 1 8 cML_refit40_83_v rIL_refit40_83_v 72 26 36 51084 275547 = (97801, 1294483) := by decide +kernel
private theorem refit40_83_v_2 : pluckerChunk 56 16 16 5 72 1 8 cML_refit40_83_v rIL_refit40_83_v 72 26 10 97801 1294483 = (103434, 1529882) := by decide +kernel
private theorem refit40_83_v_3 : pluckerChunk 56 16 16 5 72 1 8 cML_refit40_83_v rIL_refit40_83_v 72 10 0 103434 1529882 = (103434, 1529882) := by decide +kernel
private theorem refit40_83_v : pluckerUGFast 56 16 16 5 72 1 = (103434, 1529882) := by
  apply pluckerUGFast_of_chunk cMF_refit40_83_v root_refit40_83_v cm_refit40_83_v rl_refit40_83_v
  rw [show 16 + 72 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, refit40_83_v_0]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, refit40_83_v_1]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, refit40_83_v_2]
  exact refit40_83_v_3
private def cML_refit40_83_u : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 62, 66, 69, 71]
private def rIL_refit40_83_u : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63]
private theorem cMF_refit40_83_u : cFastB 16 16 5 72 16 16 = 72 := by decide +kernel
private theorem root_refit40_83_u : Nat.sqrt 72 = 8 := by decide +kernel
private theorem cm_refit40_83_u : buildCMid 16 16 5 72 (nmin (56 + 1) 16) 0 = cML_refit40_83_u := by decide +kernel
private theorem rl_refit40_83_u : buildRInf 2 72 200 1 = rIL_refit40_83_u := by decide +kernel
private theorem refit40_83_u_0 : pluckerChunk 56 16 16 5 72 2 8 cML_refit40_83_u rIL_refit40_83_u 72 26 62 0 0 = (49590, 329580) := by decide +kernel
private theorem refit40_83_u_1 : pluckerChunk 56 16 16 5 72 2 8 cML_refit40_83_u rIL_refit40_83_u 72 26 36 49590 329580 = (92646, 1347012) := by decide +kernel
private theorem refit40_83_u_2 : pluckerChunk 56 16 16 5 72 2 8 cML_refit40_83_u rIL_refit40_83_u 72 26 10 92646 1347012 = (96636, 1519795) := by decide +kernel
private theorem refit40_83_u_3 : pluckerChunk 56 16 16 5 72 2 8 cML_refit40_83_u rIL_refit40_83_u 72 10 0 96636 1519795 = (96636, 1519795) := by decide +kernel
private theorem refit40_83_u : pluckerUGFast 56 16 16 5 72 2 = (96636, 1519795) := by
  apply pluckerUGFast_of_chunk cMF_refit40_83_u root_refit40_83_u cm_refit40_83_u rl_refit40_83_u
  rw [show 16 + 72 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, refit40_83_u_0]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, refit40_83_u_1]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, refit40_83_u_2]
  exact refit40_83_u_3
theorem refit40_83_checked3101_3200 : proved 3101 3200 refit40_83 := by
  change skewCheck 3101 3200 182 2 ⟨41,56,16,16,5,1,100⟩ = true
  exact skewCheck_of_vals refit40_83_stats refit40_83_rank refit40_83_u refit40_83_v (by decide +kernel)

def refit40_84 : Device := ⟨⟨38,52,15,15,5,1,118⟩, 60, 0⟩
private theorem refit40_84_stats : triStatsFast 52 15 15 5 = (3003, 88913, 27585) := by decide +kernel
private theorem refit40_84_rank_0 : triRankChunk 38 15 15 5 53 0 0 = 34116 := by decide +kernel
private theorem refit40_84_rank : triRankFastB 38 52 15 15 5 = 34116 := by
  apply triRankFastB_of_chunk
  exact refit40_84_rank_0
private def cML_refit40_84_v : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_refit40_84_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem cMF_refit40_84_v : cFastB 15 15 5 67 15 15 = 66 := by decide +kernel
private theorem root_refit40_84_v : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_refit40_84_v : buildCMid 15 15 5 67 (nmin (52 + 1) 15) 0 = cML_refit40_84_v := by decide +kernel
private theorem rl_refit40_84_v : buildRInf 1 66 200 1 = rIL_refit40_84_v := by decide +kernel
private theorem refit40_84_v_0 : pluckerChunk 52 15 15 5 67 1 8 cML_refit40_84_v rIL_refit40_84_v 66 26 56 0 0 = (44121, 247920) := by decide +kernel
private theorem refit40_84_v_1 : pluckerChunk 52 15 15 5 67 1 8 cML_refit40_84_v rIL_refit40_84_v 66 26 30 44121 247920 = (79299, 1031053) := by decide +kernel
private theorem refit40_84_v_2 : pluckerChunk 52 15 15 5 67 1 8 cML_refit40_84_v rIL_refit40_84_v 66 26 4 79299 1031053 = (81557, 1124599) := by decide +kernel
private theorem refit40_84_v_3 : pluckerChunk 52 15 15 5 67 1 8 cML_refit40_84_v rIL_refit40_84_v 66 4 0 81557 1124599 = (81557, 1124599) := by decide +kernel
private theorem refit40_84_v : pluckerUGFast 52 15 15 5 67 1 = (81557, 1124599) := by
  apply pluckerUGFast_of_chunk cMF_refit40_84_v root_refit40_84_v cm_refit40_84_v rl_refit40_84_v
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, refit40_84_v_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, refit40_84_v_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, refit40_84_v_2]
  exact refit40_84_v_3
private def cML_refit40_84_u : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_refit40_84_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_refit40_84_u : cFastB 15 15 5 67 15 15 = 66 := by decide +kernel
private theorem root_refit40_84_u : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_refit40_84_u : buildCMid 15 15 5 67 (nmin (52 + 1) 15) 0 = cML_refit40_84_u := by decide +kernel
private theorem rl_refit40_84_u : buildRInf 0 66 200 1 = rIL_refit40_84_u := by decide +kernel
private theorem refit40_84_u_0 : pluckerChunk 52 15 15 5 67 0 8 cML_refit40_84_u rIL_refit40_84_u 66 26 56 0 0 = (45707, 193583) := by decide +kernel
private theorem refit40_84_u_1 : pluckerChunk 52 15 15 5 67 0 8 cML_refit40_84_u rIL_refit40_84_u 66 26 30 45707 193583 = (84931, 983916) := by decide +kernel
private theorem refit40_84_u_2 : pluckerChunk 52 15 15 5 67 0 8 cML_refit40_84_u rIL_refit40_84_u 66 26 4 84931 983916 = (88615, 1129891) := by decide +kernel
private theorem refit40_84_u_3 : pluckerChunk 52 15 15 5 67 0 8 cML_refit40_84_u rIL_refit40_84_u 66 4 0 88615 1129891 = (88615, 1129891) := by decide +kernel
private theorem refit40_84_u : pluckerUGFast 52 15 15 5 67 0 = (88615, 1129891) := by
  apply pluckerUGFast_of_chunk cMF_refit40_84_u root_refit40_84_u cm_refit40_84_u rl_refit40_84_u
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, refit40_84_u_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, refit40_84_u_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, refit40_84_u_2]
  exact refit40_84_u_3
theorem refit40_84_checked3101_3200 : proved 3101 3200 refit40_84 := by
  change skewCheck 3101 3200 60 0 ⟨38,52,15,15,5,1,118⟩ = true
  exact skewCheck_of_vals refit40_84_stats refit40_84_rank refit40_84_u refit40_84_v (by decide +kernel)


end Koala7039.Projection.Cases
