import ProximityPrize.SubmissionLower.ScaledRange7039P5Refit7040Rows11
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP5_78 : Device := ⟨⟨51,69,22,22,10,3,83⟩, 78, 0⟩
private theorem refitP5_78_stats : triStatsFast 69 22 22 10 = (8437, 335764, 118580) := by decide +kernel
private theorem refitP5_78_rank_0 : triRankChunk 51 22 22 10 70 0 0 = 127480 := by decide +kernel
private theorem refitP5_78_rank : triRankFastB 51 69 22 22 10 = 127480 := by
  apply triRankFastB_of_chunk
  exact refitP5_78_rank_0
private def cML_refitP5_78_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 98, 107, 115, 122, 128, 133, 137, 140, 142]
private def rIL_refitP5_78_v : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138]
private theorem cMF_refitP5_78_v : cFastB 22 22 10 91 22 22 = 143 := by decide +kernel
private theorem root_refitP5_78_v : Nat.sqrt 143 = 11 := by decide +kernel
private theorem cm_refitP5_78_v : buildCMid 22 22 10 91 (nmin (69 + 1) 22) 0 = cML_refitP5_78_v := by decide +kernel
private theorem rl_refitP5_78_v : buildRInf 3 143 200 1 = rIL_refitP5_78_v := by decide +kernel
private theorem refitP5_78_v_0 : pluckerChunk 69 22 22 10 91 3 11 cML_refitP5_78_v rIL_refitP5_78_v 143 26 87 0 0 = (90733, 554291) := by decide +kernel
private theorem refitP5_78_v_1 : pluckerChunk 69 22 22 10 91 3 11 cML_refitP5_78_v rIL_refitP5_78_v 143 26 61 90733 554291 = (232836, 3312123) := by decide +kernel
private theorem refitP5_78_v_2 : pluckerChunk 69 22 22 10 91 3 11 cML_refitP5_78_v rIL_refitP5_78_v 143 26 35 232836 3312123 = (279799, 5308914) := by decide +kernel
private theorem refitP5_78_v_3 : pluckerChunk 69 22 22 10 91 3 11 cML_refitP5_78_v rIL_refitP5_78_v 143 26 9 279799 5308914 = (280313, 5340982) := by decide +kernel
private theorem refitP5_78_v_4 : pluckerChunk 69 22 22 10 91 3 11 cML_refitP5_78_v rIL_refitP5_78_v 143 9 0 280313 5340982 = (280313, 5340982) := by decide +kernel
private theorem refitP5_78_v : pluckerUGFast 69 22 22 10 91 3 = (280313, 5340982) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_78_v root_refitP5_78_v cm_refitP5_78_v rl_refitP5_78_v
  rw [show 22 + 91 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, refitP5_78_v_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, refitP5_78_v_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, refitP5_78_v_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, refitP5_78_v_3]
  exact refitP5_78_v_4
private def cML_refitP5_78_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 98, 107, 115, 122, 128, 133, 137, 140, 142]
private def rIL_refitP5_78_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132]
private theorem cMF_refitP5_78_u : cFastB 22 22 10 91 22 22 = 143 := by decide +kernel
private theorem root_refitP5_78_u : Nat.sqrt 143 = 11 := by decide +kernel
private theorem cm_refitP5_78_u : buildCMid 22 22 10 91 (nmin (69 + 1) 22) 0 = cML_refitP5_78_u := by decide +kernel
private theorem rl_refitP5_78_u : buildRInf 0 143 200 1 = rIL_refitP5_78_u := by decide +kernel
private theorem refitP5_78_u_0 : pluckerChunk 69 22 22 10 91 0 11 cML_refitP5_78_u rIL_refitP5_78_u 143 26 87 0 0 = (95917, 285845) := by decide +kernel
private theorem refitP5_78_u_1 : pluckerChunk 69 22 22 10 91 0 11 cML_refitP5_78_u rIL_refitP5_78_u 143 26 61 95917 285845 = (260480, 2540047) := by decide +kernel
private theorem refitP5_78_u_2 : pluckerChunk 69 22 22 10 91 0 11 cML_refitP5_78_u rIL_refitP5_78_u 143 26 35 260480 2540047 = (331179, 5149473) := by decide +kernel
private theorem refitP5_78_u_3 : pluckerChunk 69 22 22 10 91 0 11 cML_refitP5_78_u rIL_refitP5_78_u 143 26 9 331179 5149473 = (335764, 5407763) := by decide +kernel
private theorem refitP5_78_u_4 : pluckerChunk 69 22 22 10 91 0 11 cML_refitP5_78_u rIL_refitP5_78_u 143 9 0 335764 5407763 = (335764, 5407763) := by decide +kernel
private theorem refitP5_78_u : pluckerUGFast 69 22 22 10 91 0 = (335764, 5407763) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_78_u root_refitP5_78_u cm_refitP5_78_u rl_refitP5_78_u
  rw [show 22 + 91 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, refitP5_78_u_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, refitP5_78_u_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, refitP5_78_u_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, refitP5_78_u_3]
  exact refitP5_78_u_4
theorem refitP5_78_checked2601_2900 : proved 2601 2900 refitP5_78 := by
  change skewCheck 2601 2900 78 0 ⟨51,69,22,22,10,3,83⟩ = true
  exact skewCheck_of_vals refitP5_78_stats refitP5_78_rank refitP5_78_u refitP5_78_v (by decide +kernel)

def refitP5_79 : Device := ⟨⟨47,64,20,20,8,1,70⟩, 69, 0⟩
private theorem refitP5_79_stats : triStatsFast 64 20 20 8 = (6435, 236886, 81072) := by decide +kernel
private theorem refitP5_79_rank_0 : triRankChunk 47 20 20 8 65 0 0 = 89312 := by decide +kernel
private theorem refitP5_79_rank : triRankFastB 47 64 20 20 8 = 89312 := by
  apply triRankFastB_of_chunk
  exact refitP5_79_rank_0
private def cML_refitP5_79_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_refitP5_79_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_refitP5_79_v : cFastB 20 20 8 84 20 20 = 117 := by decide +kernel
private theorem root_refitP5_79_v : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_refitP5_79_v : buildCMid 20 20 8 84 (nmin (64 + 1) 20) 0 = cML_refitP5_79_v := by decide +kernel
private theorem rl_refitP5_79_v : buildRInf 1 117 200 1 = rIL_refitP5_79_v := by decide +kernel
private theorem refitP5_79_v_0 : pluckerChunk 64 20 20 8 84 1 10 cML_refitP5_79_v rIL_refitP5_79_v 117 26 78 0 0 = (79647, 344044) := by decide +kernel
private theorem refitP5_79_v_1 : pluckerChunk 64 20 20 8 84 1 10 cML_refitP5_79_v rIL_refitP5_79_v 117 26 52 79647 344044 = (188489, 2272131) := by decide +kernel
private theorem refitP5_79_v_2 : pluckerChunk 64 20 20 8 84 1 10 cML_refitP5_79_v rIL_refitP5_79_v 117 26 26 188489 2272131 = (220513, 3558662) := by decide +kernel
private theorem refitP5_79_v_3 : pluckerChunk 64 20 20 8 84 1 10 cML_refitP5_79_v rIL_refitP5_79_v 117 26 0 220513 3558662 = (220613, 3564678) := by decide +kernel
private theorem refitP5_79_v : pluckerUGFast 64 20 20 8 84 1 = (220613, 3564678) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_79_v root_refitP5_79_v cm_refitP5_79_v rl_refitP5_79_v
  rw [show 20 + 84 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, refitP5_79_v_0]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, refitP5_79_v_1]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, refitP5_79_v_2]
  exact refitP5_79_v_3
private def cML_refitP5_79_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_refitP5_79_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem cMF_refitP5_79_u : cFastB 20 20 8 84 20 20 = 117 := by decide +kernel
private theorem root_refitP5_79_u : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_refitP5_79_u : buildCMid 20 20 8 84 (nmin (64 + 1) 20) 0 = cML_refitP5_79_u := by decide +kernel
private theorem rl_refitP5_79_u : buildRInf 0 117 200 1 = rIL_refitP5_79_u := by decide +kernel
private theorem refitP5_79_u_0 : pluckerChunk 64 20 20 8 84 0 10 cML_refitP5_79_u rIL_refitP5_79_u 117 26 78 0 0 = (81373, 260469) := by decide +kernel
private theorem refitP5_79_u_1 : pluckerChunk 64 20 20 8 84 0 10 cML_refitP5_79_u rIL_refitP5_79_u 117 26 52 81373 260469 = (197336, 2061024) := by decide +kernel
private theorem refitP5_79_u_2 : pluckerChunk 64 20 20 8 84 0 10 cML_refitP5_79_u rIL_refitP5_79_u 117 26 26 197336 2061024 = (236241, 3548919) := by decide +kernel
private theorem refitP5_79_u_3 : pluckerChunk 64 20 20 8 84 0 10 cML_refitP5_79_u rIL_refitP5_79_u 117 26 0 236241 3548919 = (236727, 3576883) := by decide +kernel
private theorem refitP5_79_u : pluckerUGFast 64 20 20 8 84 0 = (236727, 3576883) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_79_u root_refitP5_79_u cm_refitP5_79_u rl_refitP5_79_u
  rw [show 20 + 84 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, refitP5_79_u_0]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, refitP5_79_u_1]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, refitP5_79_u_2]
  exact refitP5_79_u_3
theorem refitP5_79_checked2601_2900 : proved 2601 2900 refitP5_79 := by
  change skewCheck 2601 2900 69 0 ⟨47,64,20,20,8,1,70⟩ = true
  exact skewCheck_of_vals refitP5_79_stats refitP5_79_rank refitP5_79_u refitP5_79_v (by decide +kernel)

def refitP5_80 : Device := ⟨⟨57,78,25,25,11,3,66⟩, 85, 0⟩
private theorem refitP5_80_stats : triStatsFast 78 25 25 11 = (11970, 538890, 190936) := by decide +kernel
private theorem refitP5_80_rank_0 : triRankChunk 57 25 25 11 70 9 0 = 190139 := by decide +kernel
private theorem refitP5_80_rank_1 : triRankChunk 57 25 25 11 9 0 190139 = 198554 := by decide +kernel
private theorem refitP5_80_rank : triRankFastB 57 78 25 25 11 = 198554 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, refitP5_80_rank_0]
  exact refitP5_80_rank_1
private def cML_refitP5_80_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_refitP5_80_v : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178]
private theorem cMF_refitP5_80_v : cFastB 25 25 11 103 25 25 = 180 := by decide +kernel
private theorem root_refitP5_80_v : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_refitP5_80_v : buildCMid 25 25 11 103 (nmin (78 + 1) 25) 0 = cML_refitP5_80_v := by decide +kernel
private theorem rl_refitP5_80_v : buildRInf 3 180 200 1 = rIL_refitP5_80_v := by decide +kernel
private theorem refitP5_80_v_0 : pluckerChunk 78 25 25 11 103 3 13 cML_refitP5_80_v rIL_refitP5_80_v 180 26 102 0 0 = (110232, 646813) := by decide +kernel
private theorem refitP5_80_v_1 : pluckerChunk 78 25 25 11 103 3 13 cML_refitP5_80_v rIL_refitP5_80_v 180 26 76 110232 646813 = (337834, 4497208) := by decide +kernel
private theorem refitP5_80_v_2 : pluckerChunk 78 25 25 11 103 3 13 cML_refitP5_80_v rIL_refitP5_80_v 180 26 50 337834 4497208 = (445817, 8926119) := by decide +kernel
private theorem refitP5_80_v_3 : pluckerChunk 78 25 25 11 103 3 13 cML_refitP5_80_v rIL_refitP5_80_v 180 26 24 445817 8926119 = (457565, 9647039) := by decide +kernel
private theorem refitP5_80_v_4 : pluckerChunk 78 25 25 11 103 3 13 cML_refitP5_80_v rIL_refitP5_80_v 180 24 0 457565 9647039 = (457565, 9647039) := by decide +kernel
private theorem refitP5_80_v : pluckerUGFast 78 25 25 11 103 3 = (457565, 9647039) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_80_v root_refitP5_80_v cm_refitP5_80_v rl_refitP5_80_v
  rw [show 25 + 103 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, refitP5_80_v_0]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, refitP5_80_v_1]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, refitP5_80_v_2]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, refitP5_80_v_3]
  exact refitP5_80_v_4
private def cML_refitP5_80_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_refitP5_80_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169]
private theorem cMF_refitP5_80_u : cFastB 25 25 11 103 25 25 = 180 := by decide +kernel
private theorem root_refitP5_80_u : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_refitP5_80_u : buildCMid 25 25 11 103 (nmin (78 + 1) 25) 0 = cML_refitP5_80_u := by decide +kernel
private theorem rl_refitP5_80_u : buildRInf 0 180 200 1 = rIL_refitP5_80_u := by decide +kernel
private theorem refitP5_80_u_0 : pluckerChunk 78 25 25 11 103 0 13 cML_refitP5_80_u rIL_refitP5_80_u 180 26 102 0 0 = (115419, 330157) := by decide +kernel
private theorem refitP5_80_u_1 : pluckerChunk 78 25 25 11 103 0 13 cML_refitP5_80_u rIL_refitP5_80_u 180 26 76 115419 330157 = (369578, 3268555) := by decide +kernel
private theorem refitP5_80_u_2 : pluckerChunk 78 25 25 11 103 0 13 cML_refitP5_80_u rIL_refitP5_80_u 180 26 50 369578 3268555 = (509536, 8105023) := by decide +kernel
private theorem refitP5_80_u_3 : pluckerChunk 78 25 25 11 103 0 13 cML_refitP5_80_u rIL_refitP5_80_u 180 26 24 509536 8105023 = (538825, 9748424) := by decide +kernel
private theorem refitP5_80_u_4 : pluckerChunk 78 25 25 11 103 0 13 cML_refitP5_80_u rIL_refitP5_80_u 180 24 0 538825 9748424 = (538825, 9748424) := by decide +kernel
private theorem refitP5_80_u : pluckerUGFast 78 25 25 11 103 0 = (538825, 9748424) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_80_u root_refitP5_80_u cm_refitP5_80_u rl_refitP5_80_u
  rw [show 25 + 103 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, refitP5_80_u_0]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, refitP5_80_u_1]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, refitP5_80_u_2]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, refitP5_80_u_3]
  exact refitP5_80_u_4
theorem refitP5_80_checked2601_2900 : proved 2601 2900 refitP5_80 := by
  change skewCheck 2601 2900 85 0 ⟨57,78,25,25,11,3,66⟩ = true
  exact skewCheck_of_vals refitP5_80_stats refitP5_80_rank refitP5_80_u refitP5_80_v (by decide +kernel)


end Koala7039.Projection.Cases
