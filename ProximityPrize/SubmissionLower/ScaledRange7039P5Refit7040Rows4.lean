import ProximityPrize.SubmissionLower.ScaledRange7039P5Refit7040Rows3
import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

def refitP5_22 : Device := ⟨⟨135,185,55,55,22,32,188⟩, 8500000, 18⟩
private theorem refitP5_22_stats : triStatsFast 185 55 55 22 = (123947, 13114531, 4341480) := by decide +kernel
private theorem refitP5_22_rank_0 : triRankChunk 135 55 55 22 70 116 0 = 386559 := by decide +kernel
private theorem refitP5_22_rank_1 : triRankChunk 135 55 55 22 70 46 386559 = 3382425 := by decide +kernel
private theorem refitP5_22_rank_2 : triRankChunk 135 55 55 22 46 0 3382425 = 4880234 := by decide +kernel
private theorem refitP5_22_rank : triRankFastB 135 185 55 55 22 = 4880234 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 70 + 116 by decide, triRankChunk_add, Nat.zero_add, refitP5_22_rank_0]
  rw [show 116 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, refitP5_22_rank_1]
  exact refitP5_22_rank_2
private def cML_refitP5_22_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 551, 572, 592, 611, 629, 646, 662, 677, 691, 704, 716, 727, 737, 746, 754, 761, 767, 772, 776, 779, 781]
private def rIL_refitP5_22_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768]
private theorem cMF_refitP5_22_v : cFastB 55 55 22 240 55 55 = 782 := by decide +kernel
private theorem root_refitP5_22_v : Nat.sqrt 782 = 27 := by decide +kernel
private theorem cm_refitP5_22_v : buildCMid 55 55 22 240 (nmin (185 + 1) 55) 0 = cML_refitP5_22_v := by decide +kernel
private theorem rl_refitP5_22_v : buildRInf 32 782 200 1 = rIL_refitP5_22_v := by decide +kernel
private theorem refitP5_22_v_0 : pluckerChunk 185 55 55 22 240 32 27 cML_refitP5_22_v rIL_refitP5_22_v 782 26 269 0 0 = (245294, 8544458) := by decide +kernel
private theorem refitP5_22_v_1 : pluckerChunk 185 55 55 22 240 32 27 cML_refitP5_22_v rIL_refitP5_22_v 782 26 243 245294 8544458 = (1652833, 61297858) := by decide +kernel
private theorem refitP5_22_v_2 : pluckerChunk 185 55 55 22 240 32 27 cML_refitP5_22_v rIL_refitP5_22_v 782 26 217 1652833 61297858 = (3862011, 169749078) := by decide +kernel
private theorem refitP5_22_v_3 : pluckerChunk 185 55 55 22 240 32 27 cML_refitP5_22_v rIL_refitP5_22_v 782 26 191 3862011 169749078 = (5560201, 296763225) := by decide +kernel
private theorem refitP5_22_v_4 : pluckerChunk 185 55 55 22 240 32 27 cML_refitP5_22_v rIL_refitP5_22_v 782 26 165 5560201 296763225 = (6729759, 414550648) := by decide +kernel
private theorem refitP5_22_v_5 : pluckerChunk 185 55 55 22 240 32 27 cML_refitP5_22_v rIL_refitP5_22_v 782 26 139 6729759 414550648 = (7370690, 495622391) := by decide +kernel
private theorem refitP5_22_v_6 : pluckerChunk 185 55 55 22 240 32 27 cML_refitP5_22_v rIL_refitP5_22_v 782 26 113 7370690 495622391 = (7527184, 519288540) := by decide +kernel
private theorem refitP5_22_v_7 : pluckerChunk 185 55 55 22 240 32 27 cML_refitP5_22_v rIL_refitP5_22_v 782 26 87 7527184 519288540 = (7527455, 519337078) := by decide +kernel
private theorem refitP5_22_v_8 : pluckerChunk 185 55 55 22 240 32 27 cML_refitP5_22_v rIL_refitP5_22_v 782 26 61 7527455 519337078 = (7527455, 519337078) := by decide +kernel
private theorem refitP5_22_v_9 : pluckerChunk 185 55 55 22 240 32 27 cML_refitP5_22_v rIL_refitP5_22_v 782 26 35 7527455 519337078 = (7527455, 519337078) := by decide +kernel
private theorem refitP5_22_v_10 : pluckerChunk 185 55 55 22 240 32 27 cML_refitP5_22_v rIL_refitP5_22_v 782 26 9 7527455 519337078 = (7527455, 519337078) := by decide +kernel
private theorem refitP5_22_v_11 : pluckerChunk 185 55 55 22 240 32 27 cML_refitP5_22_v rIL_refitP5_22_v 782 9 0 7527455 519337078 = (7527455, 519337078) := by decide +kernel
private theorem refitP5_22_v : pluckerUGFast 185 55 55 22 240 32 = (7527455, 519337078) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_22_v root_refitP5_22_v cm_refitP5_22_v rl_refitP5_22_v
  rw [show 55 + 240 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, refitP5_22_v_0]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, refitP5_22_v_1]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, refitP5_22_v_2]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, refitP5_22_v_3]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, refitP5_22_v_4]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, refitP5_22_v_5]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, refitP5_22_v_6]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, refitP5_22_v_7]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, refitP5_22_v_8]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, refitP5_22_v_9]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, refitP5_22_v_10]
  exact refitP5_22_v_11
private def cML_refitP5_22_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 551, 572, 592, 611, 629, 646, 662, 677, 691, 704, 716, 727, 737, 746, 754, 761, 767, 772, 776, 779, 781]
private def rIL_refitP5_22_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747]
private theorem cMF_refitP5_22_u : cFastB 55 55 22 240 55 55 = 782 := by decide +kernel
private theorem root_refitP5_22_u : Nat.sqrt 782 = 27 := by decide +kernel
private theorem cm_refitP5_22_u : buildCMid 55 55 22 240 (nmin (185 + 1) 55) 0 = cML_refitP5_22_u := by decide +kernel
private theorem rl_refitP5_22_u : buildRInf 18 782 200 1 = rIL_refitP5_22_u := by decide +kernel
private theorem refitP5_22_u_0 : pluckerChunk 185 55 55 22 240 18 27 cML_refitP5_22_u rIL_refitP5_22_u 782 26 269 0 0 = (269500, 5614160) := by decide +kernel
private theorem refitP5_22_u_1 : pluckerChunk 185 55 55 22 240 18 27 cML_refitP5_22_u rIL_refitP5_22_u 782 26 243 269500 5614160 = (1830899, 42253938) := by decide +kernel
private theorem refitP5_22_u_2 : pluckerChunk 185 55 55 22 240 18 27 cML_refitP5_22_u rIL_refitP5_22_u 782 26 217 1830899 42253938 = (4333162, 128798580) := by decide +kernel
private theorem refitP5_22_u_3 : pluckerChunk 185 55 55 22 240 18 27 cML_refitP5_22_u rIL_refitP5_22_u 782 26 191 4333162 128798580 = (6330560, 248737711) := by decide +kernel
private theorem refitP5_22_u_4 : pluckerChunk 185 55 55 22 240 18 27 cML_refitP5_22_u rIL_refitP5_22_u 782 26 165 6330560 248737711 = (7799326, 375008934) := by decide +kernel
private theorem refitP5_22_u_5 : pluckerChunk 185 55 55 22 240 18 27 cML_refitP5_22_u rIL_refitP5_22_u 782 26 139 7799326 375008934 = (8739460, 480123385) := by decide +kernel
private theorem refitP5_22_u_6 : pluckerChunk 185 55 55 22 240 18 27 cML_refitP5_22_u rIL_refitP5_22_u 782 26 113 8739460 480123385 = (9154126, 537033121) := by decide +kernel
private theorem refitP5_22_u_7 : pluckerChunk 185 55 55 22 240 18 27 cML_refitP5_22_u rIL_refitP5_22_u 782 26 87 9154126 537033121 = (9198511, 544178595) := by decide +kernel
private theorem refitP5_22_u_8 : pluckerChunk 185 55 55 22 240 18 27 cML_refitP5_22_u rIL_refitP5_22_u 782 26 61 9198511 544178595 = (9198511, 544178595) := by decide +kernel
private theorem refitP5_22_u_9 : pluckerChunk 185 55 55 22 240 18 27 cML_refitP5_22_u rIL_refitP5_22_u 782 26 35 9198511 544178595 = (9198511, 544178595) := by decide +kernel
private theorem refitP5_22_u_10 : pluckerChunk 185 55 55 22 240 18 27 cML_refitP5_22_u rIL_refitP5_22_u 782 26 9 9198511 544178595 = (9198511, 544178595) := by decide +kernel
private theorem refitP5_22_u_11 : pluckerChunk 185 55 55 22 240 18 27 cML_refitP5_22_u rIL_refitP5_22_u 782 9 0 9198511 544178595 = (9198511, 544178595) := by decide +kernel
private theorem refitP5_22_u : pluckerUGFast 185 55 55 22 240 18 = (9198511, 544178595) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_22_u root_refitP5_22_u cm_refitP5_22_u rl_refitP5_22_u
  rw [show 55 + 240 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, refitP5_22_u_0]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, refitP5_22_u_1]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, refitP5_22_u_2]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, refitP5_22_u_3]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, refitP5_22_u_4]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, refitP5_22_u_5]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, refitP5_22_u_6]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, refitP5_22_u_7]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, refitP5_22_u_8]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, refitP5_22_u_9]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, refitP5_22_u_10]
  exact refitP5_22_u_11
theorem refitP5_22_checked2601_2900 : proved 2601 2900 refitP5_22 := by
  change skewCheck 2601 2900 8500000 18 ⟨135,185,55,55,22,32,188⟩ = true
  exact skewCheck_of_vals refitP5_22_stats refitP5_22_rank refitP5_22_u refitP5_22_v (by decide +kernel)

def refitP5_23 : Device := ⟨⟨47,64,20,20,8,2,95⟩, 69, 0⟩
private theorem refitP5_23_stats : triStatsFast 64 20 20 8 = (6435, 236886, 81072) := by decide +kernel
private theorem refitP5_23_rank_0 : triRankChunk 47 20 20 8 65 0 0 = 89312 := by decide +kernel
private theorem refitP5_23_rank : triRankFastB 47 64 20 20 8 = 89312 := by
  apply triRankFastB_of_chunk
  exact refitP5_23_rank_0
private def cML_refitP5_23_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_refitP5_23_v : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112]
private theorem cMF_refitP5_23_v : cFastB 20 20 8 84 20 20 = 117 := by decide +kernel
private theorem root_refitP5_23_v : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_refitP5_23_v : buildCMid 20 20 8 84 (nmin (64 + 1) 20) 0 = cML_refitP5_23_v := by decide +kernel
private theorem rl_refitP5_23_v : buildRInf 2 117 200 1 = rIL_refitP5_23_v := by decide +kernel
private theorem refitP5_23_v_0 : pluckerChunk 64 20 20 8 84 2 10 cML_refitP5_23_v rIL_refitP5_23_v 117 26 78 0 0 = (77936, 423176) := by decide +kernel
private theorem refitP5_23_v_1 : pluckerChunk 64 20 20 8 84 2 10 cML_refitP5_23_v rIL_refitP5_23_v 117 26 52 77936 423176 = (180614, 2439604) := by decide +kernel
private theorem refitP5_23_v_2 : pluckerChunk 64 20 20 8 84 2 10 cML_refitP5_23_v rIL_refitP5_23_v 117 26 26 180614 2439604 = (207148, 3547119) := by decide +kernel
private theorem refitP5_23_v_3 : pluckerChunk 64 20 20 8 84 2 10 cML_refitP5_23_v rIL_refitP5_23_v 117 26 0 207148 3547119 = (207153, 3547434) := by decide +kernel
private theorem refitP5_23_v : pluckerUGFast 64 20 20 8 84 2 = (207153, 3547434) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_23_v root_refitP5_23_v cm_refitP5_23_v rl_refitP5_23_v
  rw [show 20 + 84 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, refitP5_23_v_0]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, refitP5_23_v_1]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, refitP5_23_v_2]
  exact refitP5_23_v_3
private def cML_refitP5_23_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_refitP5_23_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem cMF_refitP5_23_u : cFastB 20 20 8 84 20 20 = 117 := by decide +kernel
private theorem root_refitP5_23_u : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_refitP5_23_u : buildCMid 20 20 8 84 (nmin (64 + 1) 20) 0 = cML_refitP5_23_u := by decide +kernel
private theorem rl_refitP5_23_u : buildRInf 0 117 200 1 = rIL_refitP5_23_u := by decide +kernel
private theorem refitP5_23_u_0 : pluckerChunk 64 20 20 8 84 0 10 cML_refitP5_23_u rIL_refitP5_23_u 117 26 78 0 0 = (81373, 260469) := by decide +kernel
private theorem refitP5_23_u_1 : pluckerChunk 64 20 20 8 84 0 10 cML_refitP5_23_u rIL_refitP5_23_u 117 26 52 81373 260469 = (197336, 2061024) := by decide +kernel
private theorem refitP5_23_u_2 : pluckerChunk 64 20 20 8 84 0 10 cML_refitP5_23_u rIL_refitP5_23_u 117 26 26 197336 2061024 = (236241, 3548919) := by decide +kernel
private theorem refitP5_23_u_3 : pluckerChunk 64 20 20 8 84 0 10 cML_refitP5_23_u rIL_refitP5_23_u 117 26 0 236241 3548919 = (236727, 3576883) := by decide +kernel
private theorem refitP5_23_u : pluckerUGFast 64 20 20 8 84 0 = (236727, 3576883) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_23_u root_refitP5_23_u cm_refitP5_23_u rl_refitP5_23_u
  rw [show 20 + 84 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, refitP5_23_u_0]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, refitP5_23_u_1]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, refitP5_23_u_2]
  exact refitP5_23_u_3
theorem refitP5_23_checked2601_2900 : proved 2601 2900 refitP5_23 := by
  change skewCheck 2601 2900 69 0 ⟨47,64,20,20,8,2,95⟩ = true
  exact skewCheck_of_vals refitP5_23_stats refitP5_23_rank refitP5_23_u refitP5_23_v (by decide +kernel)

def refitP5_24 : Device := ⟨⟨44,60,17,17,7,1,147⟩, 25000, 5⟩
private theorem refitP5_24_stats : triStatsFast 60 17 17 7 = (4620, 157564, 49688) := by decide +kernel
private theorem refitP5_24_rank_0 : triRankChunk 44 17 17 7 61 0 0 = 60956 := by decide +kernel
private theorem refitP5_24_rank : triRankFastB 44 60 17 17 7 = 60956 := by
  apply triRankFastB_of_chunk
  exact refitP5_24_rank_0
private def cML_refitP5_24_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_refitP5_24_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_refitP5_24_v : cFastB 17 17 7 77 17 17 = 88 := by decide +kernel
private theorem root_refitP5_24_v : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_refitP5_24_v : buildCMid 17 17 7 77 (nmin (60 + 1) 17) 0 = cML_refitP5_24_v := by decide +kernel
private theorem rl_refitP5_24_v : buildRInf 1 88 200 1 = rIL_refitP5_24_v := by decide +kernel
private theorem refitP5_24_v_0 : pluckerChunk 60 17 17 7 77 1 9 cML_refitP5_24_v rIL_refitP5_24_v 88 26 68 0 0 = (63860, 312970) := by decide +kernel
private theorem refitP5_24_v_1 : pluckerChunk 60 17 17 7 77 1 9 cML_refitP5_24_v rIL_refitP5_24_v 88 26 42 63860 312970 = (132672, 1726206) := by decide +kernel
private theorem refitP5_24_v_2 : pluckerChunk 60 17 17 7 77 1 9 cML_refitP5_24_v rIL_refitP5_24_v 88 26 16 132672 1726206 = (146264, 2291984) := by decide +kernel
private theorem refitP5_24_v_3 : pluckerChunk 60 17 17 7 77 1 9 cML_refitP5_24_v rIL_refitP5_24_v 88 16 0 146264 2291984 = (146264, 2291984) := by decide +kernel
private theorem refitP5_24_v : pluckerUGFast 60 17 17 7 77 1 = (146264, 2291984) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_24_v root_refitP5_24_v cm_refitP5_24_v rl_refitP5_24_v
  rw [show 17 + 77 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, refitP5_24_v_0]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, refitP5_24_v_1]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, refitP5_24_v_2]
  exact refitP5_24_v_3
private def cML_refitP5_24_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_refitP5_24_u : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87]
private theorem cMF_refitP5_24_u : cFastB 17 17 7 77 17 17 = 88 := by decide +kernel
private theorem root_refitP5_24_u : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_refitP5_24_u : buildCMid 17 17 7 77 (nmin (60 + 1) 17) 0 = cML_refitP5_24_u := by decide +kernel
private theorem rl_refitP5_24_u : buildRInf 5 88 200 1 = rIL_refitP5_24_u := by decide +kernel
private theorem refitP5_24_u_0 : pluckerChunk 60 17 17 7 77 5 9 cML_refitP5_24_u rIL_refitP5_24_u 88 26 68 0 0 = (57612, 549940) := by decide +kernel
private theorem refitP5_24_u_1 : pluckerChunk 60 17 17 7 77 5 9 cML_refitP5_24_u rIL_refitP5_24_u 88 26 42 57612 549940 = (111562, 1988858) := by decide +kernel
private theorem refitP5_24_u_2 : pluckerChunk 60 17 17 7 77 5 9 cML_refitP5_24_u rIL_refitP5_24_u 88 26 16 111562 1988858 = (116853, 2234826) := by decide +kernel
private theorem refitP5_24_u_3 : pluckerChunk 60 17 17 7 77 5 9 cML_refitP5_24_u rIL_refitP5_24_u 88 16 0 116853 2234826 = (116853, 2234826) := by decide +kernel
private theorem refitP5_24_u : pluckerUGFast 60 17 17 7 77 5 = (116853, 2234826) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_24_u root_refitP5_24_u cm_refitP5_24_u rl_refitP5_24_u
  rw [show 17 + 77 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, refitP5_24_u_0]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, refitP5_24_u_1]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, refitP5_24_u_2]
  exact refitP5_24_u_3
theorem refitP5_24_checked2601_2900 : proved 2601 2900 refitP5_24 := by
  change skewCheck 2601 2900 25000 5 ⟨44,60,17,17,7,1,147⟩ = true
  exact skewCheck_of_vals refitP5_24_stats refitP5_24_rank refitP5_24_u refitP5_24_v (by decide +kernel)

def refitP5_25 : Device := ⟨⟨65,89,26,26,11,9,204⟩, 25000, 8⟩
private theorem refitP5_25_stats : triStatsFast 89 26 26 11 = (14784, 750800, 245114) := by decide +kernel
private theorem refitP5_25_rank_0 : triRankChunk 65 26 26 11 70 20 0 = 211865 := by decide +kernel
private theorem refitP5_25_rank_1 : triRankChunk 65 26 26 11 20 0 211865 = 283355 := by decide +kernel
private theorem refitP5_25_rank : triRankFastB 65 89 26 26 11 = 283355 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, refitP5_25_rank_0]
  exact refitP5_25_rank_1
private def cML_refitP5_25_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_refitP5_25_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189]
private theorem cMF_refitP5_25_v : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_refitP5_25_v : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_refitP5_25_v : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_refitP5_25_v := by decide +kernel
private theorem rl_refitP5_25_v : buildRInf 9 192 200 1 = rIL_refitP5_25_v := by decide +kernel
private theorem refitP5_25_v_0 : pluckerChunk 89 26 26 11 115 9 13 cML_refitP5_25_v rIL_refitP5_25_v 192 26 115 0 0 = (118861, 1410304) := by decide +kernel
private theorem refitP5_25_v_1 : pluckerChunk 89 26 26 11 115 9 13 cML_refitP5_25_v rIL_refitP5_25_v 192 26 89 118861 1410304 = (378097, 7671857) := by decide +kernel
private theorem refitP5_25_v_2 : pluckerChunk 89 26 26 11 115 9 13 cML_refitP5_25_v rIL_refitP5_25_v 192 26 63 378097 7671857 = (507655, 14044951) := by decide +kernel
private theorem refitP5_25_v_3 : pluckerChunk 89 26 26 11 115 9 13 cML_refitP5_25_v rIL_refitP5_25_v 192 26 37 507655 14044951 = (525346, 15287026) := by decide +kernel
private theorem refitP5_25_v_4 : pluckerChunk 89 26 26 11 115 9 13 cML_refitP5_25_v rIL_refitP5_25_v 192 26 11 525346 15287026 = (525346, 15287026) := by decide +kernel
private theorem refitP5_25_v_5 : pluckerChunk 89 26 26 11 115 9 13 cML_refitP5_25_v rIL_refitP5_25_v 192 11 0 525346 15287026 = (525346, 15287026) := by decide +kernel
private theorem refitP5_25_v : pluckerUGFast 89 26 26 11 115 9 = (525346, 15287026) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_25_v root_refitP5_25_v cm_refitP5_25_v rl_refitP5_25_v
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, refitP5_25_v_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, refitP5_25_v_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, refitP5_25_v_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, refitP5_25_v_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, refitP5_25_v_4]
  exact refitP5_25_v_5
private def cML_refitP5_25_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_refitP5_25_u : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181]
private theorem cMF_refitP5_25_u : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_refitP5_25_u : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_refitP5_25_u : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_refitP5_25_u := by decide +kernel
private theorem rl_refitP5_25_u : buildRInf 8 192 200 1 = rIL_refitP5_25_u := by decide +kernel
private theorem refitP5_25_u_0 : pluckerChunk 89 26 26 11 115 8 13 cML_refitP5_25_u rIL_refitP5_25_u 192 26 115 0 0 = (120587, 1310126) := by decide +kernel
private theorem refitP5_25_u_1 : pluckerChunk 89 26 26 11 115 8 13 cML_refitP5_25_u rIL_refitP5_25_u 192 26 89 120587 1310126 = (385631, 7408593) := by decide +kernel
private theorem refitP5_25_u_2 : pluckerChunk 89 26 26 11 115 8 13 cML_refitP5_25_u rIL_refitP5_25_u 192 26 63 385631 7408593 = (521117, 13920059) := by decide +kernel
private theorem refitP5_25_u_3 : pluckerChunk 89 26 26 11 115 8 13 cML_refitP5_25_u rIL_refitP5_25_u 192 26 37 521117 13920059 = (542027, 15368357) := by decide +kernel
private theorem refitP5_25_u_4 : pluckerChunk 89 26 26 11 115 8 13 cML_refitP5_25_u rIL_refitP5_25_u 192 26 11 542027 15368357 = (542027, 15368357) := by decide +kernel
private theorem refitP5_25_u_5 : pluckerChunk 89 26 26 11 115 8 13 cML_refitP5_25_u rIL_refitP5_25_u 192 11 0 542027 15368357 = (542027, 15368357) := by decide +kernel
private theorem refitP5_25_u : pluckerUGFast 89 26 26 11 115 8 = (542027, 15368357) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_25_u root_refitP5_25_u cm_refitP5_25_u rl_refitP5_25_u
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, refitP5_25_u_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, refitP5_25_u_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, refitP5_25_u_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, refitP5_25_u_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, refitP5_25_u_4]
  exact refitP5_25_u_5
theorem refitP5_25_checked2601_2900 : proved 2601 2900 refitP5_25 := by
  change skewCheck 2601 2900 25000 8 ⟨65,89,26,26,11,9,204⟩ = true
  exact skewCheck_of_vals refitP5_25_stats refitP5_25_rank refitP5_25_u refitP5_25_v (by decide +kernel)

def refitP5_26 : Device := ⟨⟨126,172,53,53,24,47,189⟩, 399, 4⟩
private theorem refitP5_26_stats : triStatsFast 172 53 53 24 = (109875, 10857500, 3754100) := by decide +kernel
private theorem refitP5_26_rank_0 : triRankChunk 126 53 53 24 70 103 0 = 429240 := by decide +kernel
private theorem refitP5_26_rank_1 : triRankChunk 126 53 53 24 70 33 429240 = 3378154 := by decide +kernel
private theorem refitP5_26_rank_2 : triRankChunk 126 53 53 24 33 0 3378154 = 4033309 := by decide +kernel
private theorem refitP5_26_rank : triRankFastB 126 172 53 53 24 = 4033309 := by
  apply triRankFastB_of_chunk
  rw [show 172 + 1 = 70 + 103 by decide, triRankChunk_add, Nat.zero_add, refitP5_26_rank_0]
  rw [show 103 = 70 + 33 by decide, triRankChunk_add, Nat.zero_add, refitP5_26_rank_1]
  exact refitP5_26_rank_2
private def cML_refitP5_26_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_refitP5_26_v : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721]
private theorem cMF_refitP5_26_v : cFastB 53 53 24 225 53 53 = 750 := by decide +kernel
private theorem root_refitP5_26_v : Nat.sqrt 750 = 27 := by decide +kernel
private theorem cm_refitP5_26_v : buildCMid 53 53 24 225 (nmin (172 + 1) 53) 0 = cML_refitP5_26_v := by decide +kernel
private theorem rl_refitP5_26_v : buildRInf 47 750 200 1 = rIL_refitP5_26_v := by decide +kernel
private theorem refitP5_26_v_0 : pluckerChunk 172 53 53 24 225 47 27 cML_refitP5_26_v rIL_refitP5_26_v 750 26 252 0 0 = (196882, 9812284) := by decide +kernel
private theorem refitP5_26_v_1 : pluckerChunk 172 53 53 24 225 47 27 cML_refitP5_26_v rIL_refitP5_26_v 750 26 226 196882 9812284 = (1300049, 67708421) := by decide +kernel
private theorem refitP5_26_v_2 : pluckerChunk 172 53 53 24 225 47 27 cML_refitP5_26_v rIL_refitP5_26_v 750 26 200 1300049 67708421 = (2878930, 170635084) := by decide +kernel
private theorem refitP5_26_v_3 : pluckerChunk 172 53 53 24 225 47 27 cML_refitP5_26_v rIL_refitP5_26_v 750 26 174 2878930 170635084 = (3952964, 268421123) := by decide +kernel
private theorem refitP5_26_v_4 : pluckerChunk 172 53 53 24 225 47 27 cML_refitP5_26_v rIL_refitP5_26_v 750 26 148 3952964 268421123 = (4520037, 334602899) := by decide +kernel
private theorem refitP5_26_v_5 : pluckerChunk 172 53 53 24 225 47 27 cML_refitP5_26_v rIL_refitP5_26_v 750 26 122 4520037 334602899 = (4637752, 351184752) := by decide +kernel
private theorem refitP5_26_v_6 : pluckerChunk 172 53 53 24 225 47 27 cML_refitP5_26_v rIL_refitP5_26_v 750 26 96 4637752 351184752 = (4637752, 351184752) := by decide +kernel
private theorem refitP5_26_v_7 : pluckerChunk 172 53 53 24 225 47 27 cML_refitP5_26_v rIL_refitP5_26_v 750 26 70 4637752 351184752 = (4637752, 351184752) := by decide +kernel
private theorem refitP5_26_v_8 : pluckerChunk 172 53 53 24 225 47 27 cML_refitP5_26_v rIL_refitP5_26_v 750 26 44 4637752 351184752 = (4637752, 351184752) := by decide +kernel
private theorem refitP5_26_v_9 : pluckerChunk 172 53 53 24 225 47 27 cML_refitP5_26_v rIL_refitP5_26_v 750 26 18 4637752 351184752 = (4637752, 351184752) := by decide +kernel
private theorem refitP5_26_v_10 : pluckerChunk 172 53 53 24 225 47 27 cML_refitP5_26_v rIL_refitP5_26_v 750 18 0 4637752 351184752 = (4637752, 351184752) := by decide +kernel
private theorem refitP5_26_v : pluckerUGFast 172 53 53 24 225 47 = (4637752, 351184752) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_26_v root_refitP5_26_v cm_refitP5_26_v rl_refitP5_26_v
  rw [show 53 + 225 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, refitP5_26_v_0]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, refitP5_26_v_1]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, refitP5_26_v_2]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, refitP5_26_v_3]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, refitP5_26_v_4]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, refitP5_26_v_5]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, refitP5_26_v_6]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, refitP5_26_v_7]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, refitP5_26_v_8]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, refitP5_26_v_9]
  exact refitP5_26_v_10
private def cML_refitP5_26_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_refitP5_26_u : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726]
private theorem cMF_refitP5_26_u : cFastB 53 53 24 225 53 53 = 750 := by decide +kernel
private theorem root_refitP5_26_u : Nat.sqrt 750 = 27 := by decide +kernel
private theorem cm_refitP5_26_u : buildCMid 53 53 24 225 (nmin (172 + 1) 53) 0 = cML_refitP5_26_u := by decide +kernel
private theorem rl_refitP5_26_u : buildRInf 4 750 200 1 = rIL_refitP5_26_u := by decide +kernel
private theorem refitP5_26_u_0 : pluckerChunk 172 53 53 24 225 4 27 cML_refitP5_26_u rIL_refitP5_26_u 750 26 252 0 0 = (271229, 1852941) := by decide +kernel
private theorem refitP5_26_u_1 : pluckerChunk 172 53 53 24 225 4 27 cML_refitP5_26_u rIL_refitP5_26_u 750 26 226 271229 1852941 = (1848310, 16724028) := by decide +kernel
private theorem refitP5_26_u_2 : pluckerChunk 172 53 53 24 225 4 27 cML_refitP5_26_u rIL_refitP5_26_u 750 26 200 1848310 16724028 = (4350866, 61649295) := by decide +kernel
private theorem refitP5_26_u_3 : pluckerChunk 172 53 53 24 225 4 27 cML_refitP5_26_u rIL_refitP5_26_u 750 26 174 4350866 61649295 = (6423559, 143819591) := by decide +kernel
private theorem refitP5_26_u_4 : pluckerChunk 172 53 53 24 225 4 27 cML_refitP5_26_u rIL_refitP5_26_u 750 26 148 6423559 143819591 = (7992061, 246184698) := by decide +kernel
private theorem refitP5_26_u_5 : pluckerChunk 172 53 53 24 225 4 27 cML_refitP5_26_u rIL_refitP5_26_u 750 26 122 7992061 246184698 = (9053563, 342654409) := by decide +kernel
private theorem refitP5_26_u_6 : pluckerChunk 172 53 53 24 225 4 27 cML_refitP5_26_u rIL_refitP5_26_u 750 26 96 9053563 342654409 = (9610136, 407134023) := by decide +kernel
private theorem refitP5_26_u_7 : pluckerChunk 172 53 53 24 225 4 27 cML_refitP5_26_u rIL_refitP5_26_u 750 26 70 9610136 407134023 = (9749522, 426546059) := by decide +kernel
private theorem refitP5_26_u_8 : pluckerChunk 172 53 53 24 225 4 27 cML_refitP5_26_u rIL_refitP5_26_u 750 26 44 9749522 426546059 = (9750960, 426779976) := by decide +kernel
private theorem refitP5_26_u_9 : pluckerChunk 172 53 53 24 225 4 27 cML_refitP5_26_u rIL_refitP5_26_u 750 26 18 9750960 426779976 = (9750960, 426779976) := by decide +kernel
private theorem refitP5_26_u_10 : pluckerChunk 172 53 53 24 225 4 27 cML_refitP5_26_u rIL_refitP5_26_u 750 18 0 9750960 426779976 = (9750960, 426779976) := by decide +kernel
private theorem refitP5_26_u : pluckerUGFast 172 53 53 24 225 4 = (9750960, 426779976) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_26_u root_refitP5_26_u cm_refitP5_26_u rl_refitP5_26_u
  rw [show 53 + 225 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, refitP5_26_u_0]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, refitP5_26_u_1]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, refitP5_26_u_2]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, refitP5_26_u_3]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, refitP5_26_u_4]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, refitP5_26_u_5]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, refitP5_26_u_6]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, refitP5_26_u_7]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, refitP5_26_u_8]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, refitP5_26_u_9]
  exact refitP5_26_u_10
theorem refitP5_26_checked2601_2900 : proved 2601 2900 refitP5_26 := by
  change skewCheck 2601 2900 399 4 ⟨126,172,53,53,24,47,189⟩ = true
  exact skewCheck_of_vals refitP5_26_stats refitP5_26_rank refitP5_26_u refitP5_26_v (by decide +kernel)

def refitP5_27 : Device := ⟨⟨55,75,23,23,10,3,75⟩, 79, 0⟩
private theorem refitP5_27_stats : triStatsFast 75 23 23 10 = (9933, 427581, 145662) := by decide +kernel
private theorem refitP5_27_rank_0 : triRankChunk 55 23 23 10 70 6 0 = 158155 := by decide +kernel
private theorem refitP5_27_rank_1 : triRankChunk 55 23 23 10 6 0 158155 = 161025 := by decide +kernel
private theorem refitP5_27_rank : triRankFastB 55 75 23 23 10 = 161025 := by
  apply triRankFastB_of_chunk
  rw [show 75 + 1 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, refitP5_27_rank_0]
  exact refitP5_27_rank_1
private def cML_refitP5_27_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_refitP5_27_v : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151]
private theorem cMF_refitP5_27_v : cFastB 23 23 10 98 23 23 = 154 := by decide +kernel
private theorem root_refitP5_27_v : Nat.sqrt 154 = 12 := by decide +kernel
private theorem cm_refitP5_27_v : buildCMid 23 23 10 98 (nmin (75 + 1) 23) 0 = cML_refitP5_27_v := by decide +kernel
private theorem rl_refitP5_27_v : buildRInf 3 154 200 1 = rIL_refitP5_27_v := by decide +kernel
private theorem refitP5_27_v_0 : pluckerChunk 75 23 23 10 98 3 12 cML_refitP5_27_v rIL_refitP5_27_v 154 26 95 0 0 = (102547, 615472) := by decide +kernel
private theorem refitP5_27_v_1 : pluckerChunk 75 23 23 10 98 3 12 cML_refitP5_27_v rIL_refitP5_27_v 154 26 69 102547 615472 = (281429, 3958668) := by decide +kernel
private theorem refitP5_27_v_2 : pluckerChunk 75 23 23 10 98 3 12 cML_refitP5_27_v rIL_refitP5_27_v 154 26 43 281429 3958668 = (357065, 7189355) := by decide +kernel
private theorem refitP5_27_v_3 : pluckerChunk 75 23 23 10 98 3 12 cML_refitP5_27_v rIL_refitP5_27_v 154 26 17 357065 7189355 = (361489, 7465671) := by decide +kernel
private theorem refitP5_27_v_4 : pluckerChunk 75 23 23 10 98 3 12 cML_refitP5_27_v rIL_refitP5_27_v 154 17 0 361489 7465671 = (361489, 7465671) := by decide +kernel
private theorem refitP5_27_v : pluckerUGFast 75 23 23 10 98 3 = (361489, 7465671) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_27_v root_refitP5_27_v cm_refitP5_27_v rl_refitP5_27_v
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, refitP5_27_v_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, refitP5_27_v_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, refitP5_27_v_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, refitP5_27_v_3]
  exact refitP5_27_v_4
private def cML_refitP5_27_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_refitP5_27_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144]
private theorem cMF_refitP5_27_u : cFastB 23 23 10 98 23 23 = 154 := by decide +kernel
private theorem root_refitP5_27_u : Nat.sqrt 154 = 12 := by decide +kernel
private theorem cm_refitP5_27_u : buildCMid 23 23 10 98 (nmin (75 + 1) 23) 0 = cML_refitP5_27_u := by decide +kernel
private theorem rl_refitP5_27_u : buildRInf 0 154 200 1 = rIL_refitP5_27_u := by decide +kernel
private theorem refitP5_27_u_0 : pluckerChunk 75 23 23 10 98 0 12 cML_refitP5_27_u rIL_refitP5_27_u 154 26 95 0 0 = (107731, 315280) := by decide +kernel
private theorem refitP5_27_u_1 : pluckerChunk 75 23 23 10 98 0 12 cML_refitP5_27_u rIL_refitP5_27_u 154 26 69 107731 315280 = (310392, 2960116) := by decide +kernel
private theorem refitP5_27_u_2 : pluckerChunk 75 23 23 10 98 0 12 cML_refitP5_27_u rIL_refitP5_27_u 154 26 43 310392 2960116 = (412758, 6704337) := by decide +kernel
private theorem refitP5_27_u_3 : pluckerChunk 75 23 23 10 98 0 12 cML_refitP5_27_u rIL_refitP5_27_u 154 26 17 412758 6704337 = (427518, 7546789) := by decide +kernel
private theorem refitP5_27_u_4 : pluckerChunk 75 23 23 10 98 0 12 cML_refitP5_27_u rIL_refitP5_27_u 154 17 0 427518 7546789 = (427518, 7546789) := by decide +kernel
private theorem refitP5_27_u : pluckerUGFast 75 23 23 10 98 0 = (427518, 7546789) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_27_u root_refitP5_27_u cm_refitP5_27_u rl_refitP5_27_u
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, refitP5_27_u_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, refitP5_27_u_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, refitP5_27_u_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, refitP5_27_u_3]
  exact refitP5_27_u_4
theorem refitP5_27_checked2601_2900 : proved 2601 2900 refitP5_27 := by
  change skewCheck 2601 2900 79 0 ⟨55,75,23,23,10,3,75⟩ = true
  exact skewCheck_of_vals refitP5_27_stats refitP5_27_rank refitP5_27_u refitP5_27_v (by decide +kernel)

def refitP5_28 : Device := ⟨⟨40,54,17,17,7,1,86⟩, 85, 0⟩
private theorem refitP5_28_stats : triStatsFast 54 17 17 7 = (4092, 127204, 43856) := by decide +kernel
private theorem refitP5_28_rank_0 : triRankChunk 40 17 17 7 55 0 0 = 48984 := by decide +kernel
private theorem refitP5_28_rank : triRankFastB 40 54 17 17 7 = 48984 := by
  apply triRankFastB_of_chunk
  exact refitP5_28_rank_0
private def cML_refitP5_28_v : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_refitP5_28_v : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_refitP5_28_v : cFastB 17 17 7 71 17 17 = 88 := by decide +kernel
private theorem root_refitP5_28_v : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_refitP5_28_v : buildCMid 17 17 7 71 (nmin (54 + 1) 17) 0 = cML_refitP5_28_v := by decide +kernel
private theorem rl_refitP5_28_v : buildRInf 1 88 200 1 = rIL_refitP5_28_v := by decide +kernel
private theorem refitP5_28_v_0 : pluckerChunk 54 17 17 7 71 1 9 cML_refitP5_28_v rIL_refitP5_28_v 88 26 62 0 0 = (55964, 273538) := by decide +kernel
private theorem refitP5_28_v_1 : pluckerChunk 54 17 17 7 71 1 9 cML_refitP5_28_v rIL_refitP5_28_v 88 26 36 55964 273538 = (111048, 1378926) := by decide +kernel
private theorem refitP5_28_v_2 : pluckerChunk 54 17 17 7 71 1 9 cML_refitP5_28_v rIL_refitP5_28_v 88 26 10 111048 1378926 = (117200, 1624068) := by decide +kernel
private theorem refitP5_28_v_3 : pluckerChunk 54 17 17 7 71 1 9 cML_refitP5_28_v rIL_refitP5_28_v 88 10 0 117200 1624068 = (117200, 1624068) := by decide +kernel
private theorem refitP5_28_v : pluckerUGFast 54 17 17 7 71 1 = (117200, 1624068) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_28_v root_refitP5_28_v cm_refitP5_28_v rl_refitP5_28_v
  rw [show 17 + 71 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, refitP5_28_v_0]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, refitP5_28_v_1]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, refitP5_28_v_2]
  exact refitP5_28_v_3
private def cML_refitP5_28_u : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_refitP5_28_u : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_refitP5_28_u : cFastB 17 17 7 71 17 17 = 88 := by decide +kernel
private theorem root_refitP5_28_u : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_refitP5_28_u : buildCMid 17 17 7 71 (nmin (54 + 1) 17) 0 = cML_refitP5_28_u := by decide +kernel
private theorem rl_refitP5_28_u : buildRInf 0 88 200 1 = rIL_refitP5_28_u := by decide +kernel
private theorem refitP5_28_u_0 : pluckerChunk 54 17 17 7 71 0 9 cML_refitP5_28_u rIL_refitP5_28_u 88 26 62 0 0 = (57674, 209427) := by decide +kernel
private theorem refitP5_28_u_1 : pluckerChunk 54 17 17 7 71 0 9 cML_refitP5_28_u rIL_refitP5_28_u 88 26 36 57674 209427 = (118254, 1292002) := by decide +kernel
private theorem refitP5_28_u_2 : pluckerChunk 54 17 17 7 71 0 9 cML_refitP5_28_u rIL_refitP5_28_u 88 26 10 118254 1292002 = (127159, 1630804) := by decide +kernel
private theorem refitP5_28_u_3 : pluckerChunk 54 17 17 7 71 0 9 cML_refitP5_28_u rIL_refitP5_28_u 88 10 0 127159 1630804 = (127159, 1630804) := by decide +kernel
private theorem refitP5_28_u : pluckerUGFast 54 17 17 7 71 0 = (127159, 1630804) := by
  apply pluckerUGFast_of_chunk cMF_refitP5_28_u root_refitP5_28_u cm_refitP5_28_u rl_refitP5_28_u
  rw [show 17 + 71 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, refitP5_28_u_0]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, refitP5_28_u_1]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, refitP5_28_u_2]
  exact refitP5_28_u_3
theorem refitP5_28_checked2601_2900 : proved 2601 2900 refitP5_28 := by
  change skewCheck 2601 2900 85 0 ⟨40,54,17,17,7,1,86⟩ = true
  exact skewCheck_of_vals refitP5_28_stats refitP5_28_rank refitP5_28_u refitP5_28_v (by decide +kernel)


end Koala7039.Projection.Cases
