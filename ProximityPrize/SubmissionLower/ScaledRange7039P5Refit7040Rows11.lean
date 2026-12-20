import ProximityPrize.SubmissionLower.ScaledRange7039P5Refit7040Rows10
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP5_71 : Device := ⟨⟨48,66,18,18,7,6,118⟩, 287, 0⟩
private theorem refitP5_71_stats : triStatsFast 66 18 18 7 = (5568, 207976, 63080) := by decide +kernel
private theorem refitP5_71_rank_0 : triRankChunk 48 18 18 7 67 0 0 = 79672 := by decide +kernel
private theorem refitP5_71_rank : triRankFastB 48 66 18 18 7 = 79672 := by
  apply triRankFastB_of_chunk
  exact refitP5_71_rank_0
private def cML_refitP5_71_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_refitP5_71_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93]
private theorem cMF_refitP5_71_v : cFastB 18 18 7 84 18 18 = 96 := by decide +kernel
private theorem root_refitP5_71_v : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_refitP5_71_v : buildCMid 18 18 7 84 (nmin (66 + 1) 18) 0 = cML_refitP5_71_v := by decide +kernel
private theorem rl_refitP5_71_v : buildRInf 6 96 200 1 = rIL_refitP5_71_v := by decide +kernel
private theorem refitP5_71_v_0 : pluckerChunk 66 18 18 7 84 6 9 cML_refitP5_71_v rIL_refitP5_71_v 96 26 76 0 0 = (67249, 694453) := by decide +kernel
private theorem refitP5_71_v_1 : pluckerChunk 66 18 18 7 84 6 9 cML_refitP5_71_v rIL_refitP5_71_v 96 26 50 67249 694453 = (139061, 2663459) := by decide +kernel
private theorem refitP5_71_v_2 : pluckerChunk 66 18 18 7 84 6 9 cML_refitP5_71_v rIL_refitP5_71_v 96 26 24 139061 2663459 = (151402, 3259907) := by decide +kernel
private theorem refitP5_71_v_3 : pluckerChunk 66 18 18 7 84 6 9 cML_refitP5_71_v rIL_refitP5_71_v 96 24 0 151402 3259907 = (151402, 3259907) := by decide +kernel
private theorem refitP5_71_v : pluckerUGFast 66 18 18 7 84 6 = (151402, 3259907) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_71_v root_refitP5_71_v cm_refitP5_71_v rl_refitP5_71_v
  rw [show 18 + 84 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, refitP5_71_v_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, refitP5_71_v_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, refitP5_71_v_2]
  exact refitP5_71_v_3
private def cML_refitP5_71_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_refitP5_71_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_refitP5_71_u : cFastB 18 18 7 84 18 18 = 96 := by decide +kernel
private theorem root_refitP5_71_u : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_refitP5_71_u : buildCMid 18 18 7 84 (nmin (66 + 1) 18) 0 = cML_refitP5_71_u := by decide +kernel
private theorem rl_refitP5_71_u : buildRInf 0 96 200 1 = rIL_refitP5_71_u := by decide +kernel
private theorem refitP5_71_u_0 : pluckerChunk 66 18 18 7 84 0 9 cML_refitP5_71_u rIL_refitP5_71_u 96 26 76 0 0 = (76826, 268561) := by decide +kernel
private theorem refitP5_71_u_1 : pluckerChunk 66 18 18 7 84 0 9 cML_refitP5_71_u rIL_refitP5_71_u 96 26 50 76826 268561 = (174115, 1980556) := by decide +kernel
private theorem refitP5_71_u_2 : pluckerChunk 66 18 18 7 84 0 9 cML_refitP5_71_u rIL_refitP5_71_u 96 26 24 174115 1980556 = (207378, 3335220) := by decide +kernel
private theorem refitP5_71_u_3 : pluckerChunk 66 18 18 7 84 0 9 cML_refitP5_71_u rIL_refitP5_71_u 96 24 0 207378 3335220 = (207808, 3360942) := by decide +kernel
private theorem refitP5_71_u : pluckerUGFast 66 18 18 7 84 0 = (207808, 3360942) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_71_u root_refitP5_71_u cm_refitP5_71_u rl_refitP5_71_u
  rw [show 18 + 84 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, refitP5_71_u_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, refitP5_71_u_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, refitP5_71_u_2]
  exact refitP5_71_u_3
theorem refitP5_71_checked2601_2900 : proved 2601 2900 refitP5_71 := by
  change skewCheck 2601 2900 287 0 ⟨48,66,18,18,7,6,118⟩ = true
  exact skewCheck_of_vals refitP5_71_stats refitP5_71_rank refitP5_71_u refitP5_71_v (by decide +kernel)

def refitP5_72 : Device := ⟨⟨40,54,16,16,6,1,58⟩, 279, 0⟩
private theorem refitP5_72_stats : triStatsFast 54 16 16 6 = (3619, 111650, 36099) := by decide +kernel
private theorem refitP5_72_rank_0 : triRankChunk 40 16 16 6 55 0 0 = 43770 := by decide +kernel
private theorem refitP5_72_rank : triRankFastB 40 54 16 16 6 = 43770 := by
  apply triRankFastB_of_chunk
  exact refitP5_72_rank_0
private def cML_refitP5_72_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_refitP5_72_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_refitP5_72_v : cFastB 16 16 6 70 16 16 = 77 := by decide +kernel
private theorem root_refitP5_72_v : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_refitP5_72_v : buildCMid 16 16 6 70 (nmin (54 + 1) 16) 0 = cML_refitP5_72_v := by decide +kernel
private theorem rl_refitP5_72_v : buildRInf 1 77 200 1 = rIL_refitP5_72_v := by decide +kernel
private theorem refitP5_72_v_0 : pluckerChunk 54 16 16 6 70 1 8 cML_refitP5_72_v rIL_refitP5_72_v 77 26 60 0 0 = (51484, 268892) := by decide +kernel
private theorem refitP5_72_v_1 : pluckerChunk 54 16 16 6 70 1 8 cML_refitP5_72_v rIL_refitP5_72_v 77 26 34 51484 268892 = (98162, 1261116) := by decide +kernel
private theorem refitP5_72_v_2 : pluckerChunk 54 16 16 6 70 1 8 cML_refitP5_72_v rIL_refitP5_72_v 77 26 8 98162 1261116 = (102817, 1451437) := by decide +kernel
private theorem refitP5_72_v_3 : pluckerChunk 54 16 16 6 70 1 8 cML_refitP5_72_v rIL_refitP5_72_v 77 8 0 102817 1451437 = (102817, 1451437) := by decide +kernel
private theorem refitP5_72_v : pluckerUGFast 54 16 16 6 70 1 = (102817, 1451437) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_72_v root_refitP5_72_v cm_refitP5_72_v rl_refitP5_72_v
  rw [show 16 + 70 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, refitP5_72_v_0]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, refitP5_72_v_1]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, refitP5_72_v_2]
  exact refitP5_72_v_3
private def cML_refitP5_72_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_refitP5_72_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_refitP5_72_u : cFastB 16 16 6 70 16 16 = 77 := by decide +kernel
private theorem root_refitP5_72_u : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_refitP5_72_u : buildCMid 16 16 6 70 (nmin (54 + 1) 16) 0 = cML_refitP5_72_u := by decide +kernel
private theorem rl_refitP5_72_u : buildRInf 0 77 200 1 = rIL_refitP5_72_u := by decide +kernel
private theorem refitP5_72_u_0 : pluckerChunk 54 16 16 6 70 0 8 cML_refitP5_72_u rIL_refitP5_72_u 77 26 60 0 0 = (53151, 207311) := by decide +kernel
private theorem refitP5_72_u_1 : pluckerChunk 54 16 16 6 70 0 8 cML_refitP5_72_u rIL_refitP5_72_u 77 26 34 53151 207311 = (104624, 1188517) := by decide +kernel
private theorem refitP5_72_u_2 : pluckerChunk 54 16 16 6 70 0 8 cML_refitP5_72_u rIL_refitP5_72_u 77 26 8 104624 1188517 = (111515, 1457833) := by decide +kernel
private theorem refitP5_72_u_3 : pluckerChunk 54 16 16 6 70 0 8 cML_refitP5_72_u rIL_refitP5_72_u 77 8 0 111515 1457833 = (111515, 1457833) := by decide +kernel
private theorem refitP5_72_u : pluckerUGFast 54 16 16 6 70 0 = (111515, 1457833) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_72_u root_refitP5_72_u cm_refitP5_72_u rl_refitP5_72_u
  rw [show 16 + 70 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, refitP5_72_u_0]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, refitP5_72_u_1]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, refitP5_72_u_2]
  exact refitP5_72_u_3
theorem refitP5_72_checked2601_2900 : proved 2601 2900 refitP5_72 := by
  change skewCheck 2601 2900 279 0 ⟨40,54,16,16,6,1,58⟩ = true
  exact skewCheck_of_vals refitP5_72_stats refitP5_72_rank refitP5_72_u refitP5_72_v (by decide +kernel)

def refitP5_73 : Device := ⟨⟨40,54,16,16,6,0,43⟩, 279, 0⟩
private theorem refitP5_73_stats : triStatsFast 54 16 16 6 = (3619, 111650, 36099) := by decide +kernel
private theorem refitP5_73_rank_0 : triRankChunk 40 16 16 6 55 0 0 = 43770 := by decide +kernel
private theorem refitP5_73_rank : triRankFastB 40 54 16 16 6 = 43770 := by
  apply triRankFastB_of_chunk
  exact refitP5_73_rank_0
private def cML_refitP5_73_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_refitP5_73_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_refitP5_73_v : cFastB 16 16 6 70 16 16 = 77 := by decide +kernel
private theorem root_refitP5_73_v : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_refitP5_73_v : buildCMid 16 16 6 70 (nmin (54 + 1) 16) 0 = cML_refitP5_73_v := by decide +kernel
private theorem rl_refitP5_73_v : buildRInf 0 77 200 1 = rIL_refitP5_73_v := by decide +kernel
private theorem refitP5_73_v_0 : pluckerChunk 54 16 16 6 70 0 8 cML_refitP5_73_v rIL_refitP5_73_v 77 26 60 0 0 = (53151, 207311) := by decide +kernel
private theorem refitP5_73_v_1 : pluckerChunk 54 16 16 6 70 0 8 cML_refitP5_73_v rIL_refitP5_73_v 77 26 34 53151 207311 = (104624, 1188517) := by decide +kernel
private theorem refitP5_73_v_2 : pluckerChunk 54 16 16 6 70 0 8 cML_refitP5_73_v rIL_refitP5_73_v 77 26 8 104624 1188517 = (111515, 1457833) := by decide +kernel
private theorem refitP5_73_v_3 : pluckerChunk 54 16 16 6 70 0 8 cML_refitP5_73_v rIL_refitP5_73_v 77 8 0 111515 1457833 = (111515, 1457833) := by decide +kernel
private theorem refitP5_73_v : pluckerUGFast 54 16 16 6 70 0 = (111515, 1457833) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_73_v root_refitP5_73_v cm_refitP5_73_v rl_refitP5_73_v
  rw [show 16 + 70 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, refitP5_73_v_0]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, refitP5_73_v_1]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, refitP5_73_v_2]
  exact refitP5_73_v_3
theorem refitP5_73_checked2601_2900 : proved 2601 2900 refitP5_73 := by
  change skewCheck 2601 2900 279 0 ⟨40,54,16,16,6,0,43⟩ = true
  exact skewCheck_of_vals refitP5_73_stats refitP5_73_rank refitP5_73_v refitP5_73_v (by decide +kernel)

def refitP5_74 : Device := ⟨⟨37,50,15,15,6,0,74⟩, 85, 0⟩
private theorem refitP5_74_stats : triStatsFast 50 15 15 6 = (3045, 87115, 28679) := by decide +kernel
private theorem refitP5_74_rank_0 : triRankChunk 37 15 15 6 51 0 0 = 33998 := by decide +kernel
private theorem refitP5_74_rank : triRankFastB 37 50 15 15 6 = 33998 := by
  apply triRankFastB_of_chunk
  exact refitP5_74_rank_0
private def cML_refitP5_74_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_refitP5_74_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_refitP5_74_v : cFastB 15 15 6 65 15 15 = 70 := by decide +kernel
private theorem root_refitP5_74_v : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_refitP5_74_v : buildCMid 15 15 6 65 (nmin (50 + 1) 15) 0 = cML_refitP5_74_v := by decide +kernel
private theorem rl_refitP5_74_v : buildRInf 0 70 200 1 = rIL_refitP5_74_v := by decide +kernel
private theorem refitP5_74_v_0 : pluckerChunk 50 15 15 6 65 0 8 cML_refitP5_74_v rIL_refitP5_74_v 70 26 54 0 0 = (45648, 186779) := by decide +kernel
private theorem refitP5_74_v_1 : pluckerChunk 50 15 15 6 65 0 8 cML_refitP5_74_v rIL_refitP5_74_v 70 26 28 45648 186779 = (84196, 942066) := by decide +kernel
private theorem refitP5_74_v_2 : pluckerChunk 50 15 15 6 65 0 8 cML_refitP5_74_v rIL_refitP5_74_v 70 26 2 84196 942066 = (87073, 1053461) := by decide +kernel
private theorem refitP5_74_v_3 : pluckerChunk 50 15 15 6 65 0 8 cML_refitP5_74_v rIL_refitP5_74_v 70 2 0 87073 1053461 = (87073, 1053461) := by decide +kernel
private theorem refitP5_74_v : pluckerUGFast 50 15 15 6 65 0 = (87073, 1053461) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_74_v root_refitP5_74_v cm_refitP5_74_v rl_refitP5_74_v
  rw [show 15 + 65 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, refitP5_74_v_0]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, refitP5_74_v_1]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, refitP5_74_v_2]
  exact refitP5_74_v_3
theorem refitP5_74_checked2601_2900 : proved 2601 2900 refitP5_74 := by
  change skewCheck 2601 2900 85 0 ⟨37,50,15,15,6,0,74⟩ = true
  exact skewCheck_of_vals refitP5_74_stats refitP5_74_rank refitP5_74_v refitP5_74_v (by decide +kernel)

def refitP5_75 : Device := ⟨⟨31,42,12,12,4,0,250⟩, 229, 0⟩
private theorem refitP5_75_stats : triStatsFast 42 12 12 4 = (1665, 39765, 12190) := by decide +kernel
private theorem refitP5_75_rank_0 : triRankChunk 31 12 12 4 43 0 0 = 15730 := by decide +kernel
private theorem refitP5_75_rank : triRankFastB 31 42 12 12 4 = 15730 := by
  apply triRankFastB_of_chunk
  exact refitP5_75_rank_0
private def cML_refitP5_75_v : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_refitP5_75_v : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_refitP5_75_v : cFastB 12 12 4 54 12 12 = 45 := by decide +kernel
private theorem root_refitP5_75_v : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_refitP5_75_v : buildCMid 12 12 4 54 (nmin (42 + 1) 12) 0 = cML_refitP5_75_v := by decide +kernel
private theorem rl_refitP5_75_v : buildRInf 0 45 200 1 = rIL_refitP5_75_v := by decide +kernel
private theorem refitP5_75_v_0 : pluckerChunk 42 12 12 4 54 0 6 cML_refitP5_75_v rIL_refitP5_75_v 45 26 40 0 0 = (26493, 135438) := by decide +kernel
private theorem refitP5_75_v_1 : pluckerChunk 42 12 12 4 54 0 6 cML_refitP5_75_v rIL_refitP5_75_v 45 26 14 26493 135438 = (39645, 414183) := by decide +kernel
private theorem refitP5_75_v_2 : pluckerChunk 42 12 12 4 54 0 6 cML_refitP5_75_v rIL_refitP5_75_v 45 14 0 39645 414183 = (39660, 414787) := by decide +kernel
private theorem refitP5_75_v : pluckerUGFast 42 12 12 4 54 0 = (39660, 414787) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_75_v root_refitP5_75_v cm_refitP5_75_v rl_refitP5_75_v
  rw [show 12 + 54 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, refitP5_75_v_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, refitP5_75_v_1]
  exact refitP5_75_v_2
theorem refitP5_75_checked2601_2900 : proved 2601 2900 refitP5_75 := by
  change skewCheck 2601 2900 229 0 ⟨31,42,12,12,4,0,250⟩ = true
  exact skewCheck_of_vals refitP5_75_stats refitP5_75_rank refitP5_75_v refitP5_75_v (by decide +kernel)

def refitP5_76 : Device := ⟨⟨46,63,17,17,6,7,360⟩, 286, 0⟩
private theorem refitP5_76_stats : triStatsFast 63 17 17 6 = (4662, 165998, 49168) := by decide +kernel
private theorem refitP5_76_rank_0 : triRankChunk 46 17 17 6 64 0 0 = 64456 := by decide +kernel
private theorem refitP5_76_rank : triRankFastB 46 63 17 17 6 = 64456 := by
  apply triRankFastB_of_chunk
  exact refitP5_76_rank_0
private def cML_refitP5_76_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_refitP5_76_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72]
private theorem cMF_refitP5_76_v : cFastB 17 17 6 80 17 17 = 84 := by decide +kernel
private theorem root_refitP5_76_v : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_refitP5_76_v : buildCMid 17 17 6 80 (nmin (63 + 1) 17) 0 = cML_refitP5_76_v := by decide +kernel
private theorem rl_refitP5_76_v : buildRInf 7 84 200 1 = rIL_refitP5_76_v := by decide +kernel
private theorem refitP5_76_v_0 : pluckerChunk 63 17 17 6 80 7 9 cML_refitP5_76_v rIL_refitP5_76_v 84 26 71 0 0 = (56802, 667806) := by decide +kernel
private theorem refitP5_76_v_1 : pluckerChunk 63 17 17 6 80 7 9 cML_refitP5_76_v rIL_refitP5_76_v 84 26 45 56802 667806 = (109426, 2207604) := by decide +kernel
private theorem refitP5_76_v_2 : pluckerChunk 63 17 17 6 80 7 9 cML_refitP5_76_v rIL_refitP5_76_v 84 26 19 109426 2207604 = (114866, 2475329) := by decide +kernel
private theorem refitP5_76_v_3 : pluckerChunk 63 17 17 6 80 7 9 cML_refitP5_76_v rIL_refitP5_76_v 84 19 0 114866 2475329 = (114866, 2475329) := by decide +kernel
private theorem refitP5_76_v : pluckerUGFast 63 17 17 6 80 7 = (114866, 2475329) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_76_v root_refitP5_76_v cm_refitP5_76_v rl_refitP5_76_v
  rw [show 17 + 80 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, refitP5_76_v_0]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, refitP5_76_v_1]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, refitP5_76_v_2]
  exact refitP5_76_v_3
private def cML_refitP5_76_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_refitP5_76_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_refitP5_76_u : cFastB 17 17 6 80 17 17 = 84 := by decide +kernel
private theorem root_refitP5_76_u : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_refitP5_76_u : buildCMid 17 17 6 80 (nmin (63 + 1) 17) 0 = cML_refitP5_76_u := by decide +kernel
private theorem rl_refitP5_76_u : buildRInf 0 84 200 1 = rIL_refitP5_76_u := by decide +kernel
private theorem refitP5_76_u_0 : pluckerChunk 63 17 17 6 80 0 9 cML_refitP5_76_u rIL_refitP5_76_u 84 26 71 0 0 = (67200, 251824) := by decide +kernel
private theorem refitP5_76_u_1 : pluckerChunk 63 17 17 6 80 0 9 cML_refitP5_76_u rIL_refitP5_76_u 84 26 45 67200 251824 = (144066, 1689737) := by decide +kernel
private theorem refitP5_76_u_2 : pluckerChunk 63 17 17 6 80 0 9 cML_refitP5_76_u rIL_refitP5_76_u 84 26 19 144066 1689737 = (165612, 2574426) := by decide +kernel
private theorem refitP5_76_u_3 : pluckerChunk 63 17 17 6 80 0 9 cML_refitP5_76_u rIL_refitP5_76_u 84 19 0 165612 2574426 = (165630, 2575525) := by decide +kernel
private theorem refitP5_76_u : pluckerUGFast 63 17 17 6 80 0 = (165630, 2575525) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_76_u root_refitP5_76_u cm_refitP5_76_u rl_refitP5_76_u
  rw [show 17 + 80 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, refitP5_76_u_0]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, refitP5_76_u_1]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, refitP5_76_u_2]
  exact refitP5_76_u_3
theorem refitP5_76_checked2601_2900 : proved 2601 2900 refitP5_76 := by
  change skewCheck 2601 2900 286 0 ⟨46,63,17,17,6,7,360⟩ = true
  exact skewCheck_of_vals refitP5_76_stats refitP5_76_rank refitP5_76_u refitP5_76_v (by decide +kernel)

def refitP5_77 : Device := ⟨⟨46,63,17,17,6,5,147⟩, 286, 0⟩
private theorem refitP5_77_stats : triStatsFast 63 17 17 6 = (4662, 165998, 49168) := by decide +kernel
private theorem refitP5_77_rank_0 : triRankChunk 46 17 17 6 64 0 0 = 64456 := by decide +kernel
private theorem refitP5_77_rank : triRankFastB 46 63 17 17 6 = 64456 := by
  apply triRankFastB_of_chunk
  exact refitP5_77_rank_0
private def cML_refitP5_77_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_refitP5_77_v : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem cMF_refitP5_77_v : cFastB 17 17 6 80 17 17 = 84 := by decide +kernel
private theorem root_refitP5_77_v : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_refitP5_77_v : buildCMid 17 17 6 80 (nmin (63 + 1) 17) 0 = cML_refitP5_77_v := by decide +kernel
private theorem rl_refitP5_77_v : buildRInf 5 84 200 1 = rIL_refitP5_77_v := by decide +kernel
private theorem refitP5_77_v_0 : pluckerChunk 63 17 17 6 80 5 9 cML_refitP5_77_v rIL_refitP5_77_v 84 26 71 0 0 = (59512, 574310) := by decide +kernel
private theorem refitP5_77_v_1 : pluckerChunk 63 17 17 6 80 5 9 cML_refitP5_77_v rIL_refitP5_77_v 84 26 45 59512 574310 = (117128, 2137456) := by decide +kernel
private theorem refitP5_77_v_2 : pluckerChunk 63 17 17 6 80 5 9 cML_refitP5_77_v rIL_refitP5_77_v 84 26 19 117128 2137456 = (124978, 2510222) := by decide +kernel
private theorem refitP5_77_v_3 : pluckerChunk 63 17 17 6 80 5 9 cML_refitP5_77_v rIL_refitP5_77_v 84 19 0 124978 2510222 = (124978, 2510222) := by decide +kernel
private theorem refitP5_77_v : pluckerUGFast 63 17 17 6 80 5 = (124978, 2510222) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_77_v root_refitP5_77_v cm_refitP5_77_v rl_refitP5_77_v
  rw [show 17 + 80 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, refitP5_77_v_0]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, refitP5_77_v_1]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, refitP5_77_v_2]
  exact refitP5_77_v_3
private def cML_refitP5_77_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_refitP5_77_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_refitP5_77_u : cFastB 17 17 6 80 17 17 = 84 := by decide +kernel
private theorem root_refitP5_77_u : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_refitP5_77_u : buildCMid 17 17 6 80 (nmin (63 + 1) 17) 0 = cML_refitP5_77_u := by decide +kernel
private theorem rl_refitP5_77_u : buildRInf 0 84 200 1 = rIL_refitP5_77_u := by decide +kernel
private theorem refitP5_77_u_0 : pluckerChunk 63 17 17 6 80 0 9 cML_refitP5_77_u rIL_refitP5_77_u 84 26 71 0 0 = (67200, 251824) := by decide +kernel
private theorem refitP5_77_u_1 : pluckerChunk 63 17 17 6 80 0 9 cML_refitP5_77_u rIL_refitP5_77_u 84 26 45 67200 251824 = (144066, 1689737) := by decide +kernel
private theorem refitP5_77_u_2 : pluckerChunk 63 17 17 6 80 0 9 cML_refitP5_77_u rIL_refitP5_77_u 84 26 19 144066 1689737 = (165612, 2574426) := by decide +kernel
private theorem refitP5_77_u_3 : pluckerChunk 63 17 17 6 80 0 9 cML_refitP5_77_u rIL_refitP5_77_u 84 19 0 165612 2574426 = (165630, 2575525) := by decide +kernel
private theorem refitP5_77_u : pluckerUGFast 63 17 17 6 80 0 = (165630, 2575525) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_77_u root_refitP5_77_u cm_refitP5_77_u rl_refitP5_77_u
  rw [show 17 + 80 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, refitP5_77_u_0]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, refitP5_77_u_1]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, refitP5_77_u_2]
  exact refitP5_77_u_3
theorem refitP5_77_checked2601_2900 : proved 2601 2900 refitP5_77 := by
  change skewCheck 2601 2900 286 0 ⟨46,63,17,17,6,5,147⟩ = true
  exact skewCheck_of_vals refitP5_77_stats refitP5_77_rank refitP5_77_u refitP5_77_v (by decide +kernel)


end Koala7039.Projection.Cases
