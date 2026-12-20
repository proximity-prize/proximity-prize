import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part18
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats114_31_31_12 : triStatsFast 114 31 31 12 = (25870, 1668940, 507702) := by decide +kernel

private theorem projectionRank83_114_31_31_12_0 : triRankChunk 83 31 31 12 70 45 0 = 222144 := by decide +kernel
private theorem projectionRank83_114_31_31_12_1 : triRankChunk 83 31 31 12 45 0 222144 = 636714 := by decide +kernel
theorem projectionRank83_114_31_31_12 : triRankFastB 83 114 31 31 12 = 636714 := by
  apply triRankFastB_of_chunk
  rw [show 114 + 1 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, projectionRank83_114_31_31_12_0]
  exact projectionRank83_114_31_31_12_1
private def cML_projectionUG114_31_31_12_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_projectionUG114_31_31_12_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255]
private theorem cMF_projectionUG114_31_31_12_10 : cFastB 31 31 12 145 31 31 = 260 := by decide +kernel
private theorem root_projectionUG114_31_31_12_10 : Nat.sqrt 260 = 16 := by decide +kernel
private theorem cm_projectionUG114_31_31_12_10 : buildCMid 31 31 12 145 (nmin (114 + 1) 31) 0 = cML_projectionUG114_31_31_12_10 := by decide +kernel
private theorem rl_projectionUG114_31_31_12_10 : buildRInf 10 260 200 1 = rIL_projectionUG114_31_31_12_10 := by decide +kernel
private theorem projectionUG114_31_31_12_10_0 : pluckerChunk 114 31 31 12 145 10 16 cML_projectionUG114_31_31_12_10 rIL_projectionUG114_31_31_12_10 260 26 150 0 0 = (160573, 2062395) := by decide +kernel
private theorem projectionUG114_31_31_12_10_1 : pluckerChunk 114 31 31 12 145 10 16 cML_projectionUG114_31_31_12_10 rIL_projectionUG114_31_31_12_10 260 26 124 160573 2062395 = (667709, 13243038) := by decide +kernel
private theorem projectionUG114_31_31_12_10_2 : pluckerChunk 114 31 31 12 145 10 16 cML_projectionUG114_31_31_12_10 rIL_projectionUG114_31_31_12_10 260 26 98 667709 13243038 = (1018189, 29644488) := by decide +kernel
private theorem projectionUG114_31_31_12_10_3 : pluckerChunk 114 31 31 12 145 10 16 cML_projectionUG114_31_31_12_10 rIL_projectionUG114_31_31_12_10 260 26 72 1018189 29644488 = (1192909, 42213012) := by decide +kernel
private theorem projectionUG114_31_31_12_10_4 : pluckerChunk 114 31 31 12 145 10 16 cML_projectionUG114_31_31_12_10 rIL_projectionUG114_31_31_12_10 260 26 46 1192909 42213012 = (1217379, 44500422) := by decide +kernel
private theorem projectionUG114_31_31_12_10_5 : pluckerChunk 114 31 31 12 145 10 16 cML_projectionUG114_31_31_12_10 rIL_projectionUG114_31_31_12_10 260 26 20 1217379 44500422 = (1217379, 44500422) := by decide +kernel
private theorem projectionUG114_31_31_12_10_6 : pluckerChunk 114 31 31 12 145 10 16 cML_projectionUG114_31_31_12_10 rIL_projectionUG114_31_31_12_10 260 20 0 1217379 44500422 = (1217379, 44500422) := by decide +kernel
theorem projectionUG114_31_31_12_10 : pluckerUGFast 114 31 31 12 145 10 = (1217379, 44500422) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG114_31_31_12_10 root_projectionUG114_31_31_12_10 cm_projectionUG114_31_31_12_10 rl_projectionUG114_31_31_12_10
  rw [show 31 + 145 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, projectionUG114_31_31_12_10_0]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, projectionUG114_31_31_12_10_1]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, projectionUG114_31_31_12_10_2]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, projectionUG114_31_31_12_10_3]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, projectionUG114_31_31_12_10_4]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, projectionUG114_31_31_12_10_5]
  exact projectionUG114_31_31_12_10_6
private def cML_projectionUG114_31_31_12_21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_projectionUG114_31_31_12_21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243]
private theorem cMF_projectionUG114_31_31_12_21 : cFastB 31 31 12 145 31 31 = 260 := by decide +kernel
private theorem root_projectionUG114_31_31_12_21 : Nat.sqrt 260 = 16 := by decide +kernel
private theorem cm_projectionUG114_31_31_12_21 : buildCMid 31 31 12 145 (nmin (114 + 1) 31) 0 = cML_projectionUG114_31_31_12_21 := by decide +kernel
private theorem rl_projectionUG114_31_31_12_21 : buildRInf 21 260 200 1 = rIL_projectionUG114_31_31_12_21 := by decide +kernel
private theorem projectionUG114_31_31_12_21_0 : pluckerChunk 114 31 31 12 145 21 16 cML_projectionUG114_31_31_12_21 rIL_projectionUG114_31_31_12_21 260 26 150 0 0 = (141554, 3375784) := by decide +kernel
private theorem projectionUG114_31_31_12_21_1 : pluckerChunk 114 31 31 12 145 21 16 cML_projectionUG114_31_31_12_21 rIL_projectionUG114_31_31_12_21 260 26 124 141554 3375784 = (574417, 17778688) := by decide +kernel
private theorem projectionUG114_31_31_12_21_2 : pluckerChunk 114 31 31 12 145 21 16 cML_projectionUG114_31_31_12_21 rIL_projectionUG114_31_31_12_21 260 26 98 574417 17778688 = (847573, 33633020) := by decide +kernel
private theorem projectionUG114_31_31_12_21_3 : pluckerChunk 114 31 31 12 145 21 16 cML_projectionUG114_31_31_12_21 rIL_projectionUG114_31_31_12_21 260 26 72 847573 33633020 = (945884, 41716509) := by decide +kernel
private theorem projectionUG114_31_31_12_21_4 : pluckerChunk 114 31 31 12 145 21 16 cML_projectionUG114_31_31_12_21 rIL_projectionUG114_31_31_12_21 260 26 46 945884 41716509 = (947722, 41907766) := by decide +kernel
private theorem projectionUG114_31_31_12_21_5 : pluckerChunk 114 31 31 12 145 21 16 cML_projectionUG114_31_31_12_21 rIL_projectionUG114_31_31_12_21 260 26 20 947722 41907766 = (947722, 41907766) := by decide +kernel
private theorem projectionUG114_31_31_12_21_6 : pluckerChunk 114 31 31 12 145 21 16 cML_projectionUG114_31_31_12_21 rIL_projectionUG114_31_31_12_21 260 20 0 947722 41907766 = (947722, 41907766) := by decide +kernel
theorem projectionUG114_31_31_12_21 : pluckerUGFast 114 31 31 12 145 21 = (947722, 41907766) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG114_31_31_12_21 root_projectionUG114_31_31_12_21 cm_projectionUG114_31_31_12_21 rl_projectionUG114_31_31_12_21
  rw [show 31 + 145 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, projectionUG114_31_31_12_21_0]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, projectionUG114_31_31_12_21_1]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, projectionUG114_31_31_12_21_2]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, projectionUG114_31_31_12_21_3]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, projectionUG114_31_31_12_21_4]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, projectionUG114_31_31_12_21_5]
  exact projectionUG114_31_31_12_21_6
theorem projectionStats115_35_35_14 : triStatsFast 115 35 35 14 = (32505, 2143735, 721770) := by decide +kernel

private theorem projectionRank84_115_35_35_14_0 : triRankChunk 84 35 35 14 70 46 0 = 291525 := by decide +kernel
private theorem projectionRank84_115_35_35_14_1 : triRankChunk 84 35 35 14 46 0 291525 = 797360 := by decide +kernel
theorem projectionRank84_115_35_35_14 : triRankFastB 84 115 35 35 14 = 797360 := by
  apply triRankFastB_of_chunk
  rw [show 115 + 1 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, projectionRank84_115_35_35_14_0]
  exact projectionRank84_115_35_35_14_1
private def cML_projectionUG115_35_35_14_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327, 329]
private def rIL_projectionUG115_35_35_14_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324]
private theorem cMF_projectionUG115_35_35_14_0 : cFastB 35 35 14 150 35 35 = 330 := by decide +kernel
private theorem root_projectionUG115_35_35_14_0 : Nat.sqrt 330 = 18 := by decide +kernel
private theorem cm_projectionUG115_35_35_14_0 : buildCMid 35 35 14 150 (nmin (115 + 1) 35) 0 = cML_projectionUG115_35_35_14_0 := by decide +kernel
private theorem rl_projectionUG115_35_35_14_0 : buildRInf 0 330 200 1 = rIL_projectionUG115_35_35_14_0 := by decide +kernel
private theorem projectionUG115_35_35_14_0_0 : pluckerChunk 115 35 35 14 150 0 18 cML_projectionUG115_35_35_14_0 rIL_projectionUG115_35_35_14_0 330 26 159 0 0 = (179592, 510180) := by decide +kernel
private theorem projectionUG115_35_35_14_0_1 : pluckerChunk 115 35 35 14 150 0 18 cML_projectionUG115_35_35_14_0 rIL_projectionUG115_35_35_14_0 330 26 133 179592 510180 = (905165, 5870331) := by decide +kernel
private theorem projectionUG115_35_35_14_0_2 : pluckerChunk 115 35 35 14 150 0 18 cML_projectionUG115_35_35_14_0 rIL_projectionUG115_35_35_14_0 330 26 107 905165 5870331 = (1530931, 21389674) := by decide +kernel
private theorem projectionUG115_35_35_14_0_3 : pluckerChunk 115 35 35 14 150 0 18 cML_projectionUG115_35_35_14_0 rIL_projectionUG115_35_35_14_0 330 26 81 1530931 21389674 = (1936219, 41621171) := by decide +kernel
private theorem projectionUG115_35_35_14_0_4 : pluckerChunk 115 35 35 14 150 0 18 cML_projectionUG115_35_35_14_0 rIL_projectionUG115_35_35_14_0 330 26 55 1936219 41621171 = (2119771, 55274352) := by decide +kernel
private theorem projectionUG115_35_35_14_0_5 : pluckerChunk 115 35 35 14 150 0 18 cML_projectionUG115_35_35_14_0 rIL_projectionUG115_35_35_14_0 330 26 29 2119771 55274352 = (2141671, 57361610) := by decide +kernel
private theorem projectionUG115_35_35_14_0_6 : pluckerChunk 115 35 35 14 150 0 18 cML_projectionUG115_35_35_14_0 rIL_projectionUG115_35_35_14_0 330 26 3 2141671 57361610 = (2141671, 57361610) := by decide +kernel
private theorem projectionUG115_35_35_14_0_7 : pluckerChunk 115 35 35 14 150 0 18 cML_projectionUG115_35_35_14_0 rIL_projectionUG115_35_35_14_0 330 3 0 2141671 57361610 = (2141671, 57361610) := by decide +kernel
theorem projectionUG115_35_35_14_0 : pluckerUGFast 115 35 35 14 150 0 = (2141671, 57361610) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG115_35_35_14_0 root_projectionUG115_35_35_14_0 cm_projectionUG115_35_35_14_0 rl_projectionUG115_35_35_14_0
  rw [show 35 + 150 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_0_0]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_0_1]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_0_2]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_0_3]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_0_4]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_0_5]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_0_6]
  exact projectionUG115_35_35_14_0_7
private def cML_projectionUG115_35_35_14_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327, 329]
private def rIL_projectionUG115_35_35_14_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315]
private theorem cMF_projectionUG115_35_35_14_2 : cFastB 35 35 14 150 35 35 = 330 := by decide +kernel
private theorem root_projectionUG115_35_35_14_2 : Nat.sqrt 330 = 18 := by decide +kernel
private theorem cm_projectionUG115_35_35_14_2 : buildCMid 35 35 14 150 (nmin (115 + 1) 35) 0 = cML_projectionUG115_35_35_14_2 := by decide +kernel
private theorem rl_projectionUG115_35_35_14_2 : buildRInf 2 330 200 1 = rIL_projectionUG115_35_35_14_2 := by decide +kernel
private theorem projectionUG115_35_35_14_2_0 : pluckerChunk 115 35 35 14 150 2 18 cML_projectionUG115_35_35_14_2 rIL_projectionUG115_35_35_14_2 330 26 159 0 0 = (176134, 852718) := by decide +kernel
private theorem projectionUG115_35_35_14_2_1 : pluckerChunk 115 35 35 14 150 2 18 cML_projectionUG115_35_35_14_2 rIL_projectionUG115_35_35_14_2 330 26 133 176134 852718 = (879968, 7938113) := by decide +kernel
private theorem projectionUG115_35_35_14_2_2 : pluckerChunk 115 35 35 14 150 2 18 cML_projectionUG115_35_35_14_2 rIL_projectionUG115_35_35_14_2 330 26 107 879968 7938113 = (1463683, 25232416) := by decide +kernel
private theorem projectionUG115_35_35_14_2_3 : pluckerChunk 115 35 35 14 150 2 18 cML_projectionUG115_35_35_14_2 rIL_projectionUG115_35_35_14_2 330 26 81 1463683 25232416 = (1825057, 45095753) := by decide +kernel
private theorem projectionUG115_35_35_14_2_4 : pluckerChunk 115 35 35 14 150 2 18 cML_projectionUG115_35_35_14_2 rIL_projectionUG115_35_35_14_2 330 26 55 1825057 45095753 = (1966751, 56293890) := by decide +kernel
private theorem projectionUG115_35_35_14_2_5 : pluckerChunk 115 35 35 14 150 2 18 cML_projectionUG115_35_35_14_2 rIL_projectionUG115_35_35_14_2 330 26 29 1966751 56293890 = (1975732, 57188761) := by decide +kernel
private theorem projectionUG115_35_35_14_2_6 : pluckerChunk 115 35 35 14 150 2 18 cML_projectionUG115_35_35_14_2 rIL_projectionUG115_35_35_14_2 330 26 3 1975732 57188761 = (1975732, 57188761) := by decide +kernel
private theorem projectionUG115_35_35_14_2_7 : pluckerChunk 115 35 35 14 150 2 18 cML_projectionUG115_35_35_14_2 rIL_projectionUG115_35_35_14_2 330 3 0 1975732 57188761 = (1975732, 57188761) := by decide +kernel
theorem projectionUG115_35_35_14_2 : pluckerUGFast 115 35 35 14 150 2 = (1975732, 57188761) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG115_35_35_14_2 root_projectionUG115_35_35_14_2 cm_projectionUG115_35_35_14_2 rl_projectionUG115_35_35_14_2
  rw [show 35 + 150 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_2_0]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_2_1]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_2_2]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_2_3]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_2_4]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_2_5]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_2_6]
  exact projectionUG115_35_35_14_2_7
private def cML_projectionUG115_35_35_14_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327, 329]
private def rIL_projectionUG115_35_35_14_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317]
private theorem cMF_projectionUG115_35_35_14_6 : cFastB 35 35 14 150 35 35 = 330 := by decide +kernel
private theorem root_projectionUG115_35_35_14_6 : Nat.sqrt 330 = 18 := by decide +kernel
private theorem cm_projectionUG115_35_35_14_6 : buildCMid 35 35 14 150 (nmin (115 + 1) 35) 0 = cML_projectionUG115_35_35_14_6 := by decide +kernel
private theorem rl_projectionUG115_35_35_14_6 : buildRInf 6 330 200 1 = rIL_projectionUG115_35_35_14_6 := by decide +kernel
private theorem projectionUG115_35_35_14_6_0 : pluckerChunk 115 35 35 14 150 6 18 cML_projectionUG115_35_35_14_6 rIL_projectionUG115_35_35_14_6 330 26 159 0 0 = (169218, 1496298) := by decide +kernel
private theorem projectionUG115_35_35_14_6_1 : pluckerChunk 115 35 35 14 150 6 18 cML_projectionUG115_35_35_14_6 rIL_projectionUG115_35_35_14_6 330 26 133 169218 1496298 = (832193, 11524387) := by decide +kernel
private theorem projectionUG115_35_35_14_6_2 : pluckerChunk 115 35 35 14 150 6 18 cML_projectionUG115_35_35_14_6 rIL_projectionUG115_35_35_14_6 330 26 107 832193 11524387 = (1350654, 30838236) := by decide +kernel
private theorem projectionUG115_35_35_14_6_3 : pluckerChunk 115 35 35 14 150 6 18 cML_projectionUG115_35_35_14_6 rIL_projectionUG115_35_35_14_6 330 26 81 1350654 30838236 = (1646040, 49338575) := by decide +kernel
private theorem projectionUG115_35_35_14_6_4 : pluckerChunk 115 35 35 14 150 6 18 cML_projectionUG115_35_35_14_6 rIL_projectionUG115_35_35_14_6 330 26 55 1646040 49338575 = (1728681, 56436807) := by decide +kernel
private theorem projectionUG115_35_35_14_6_5 : pluckerChunk 115 35 35 14 150 6 18 cML_projectionUG115_35_35_14_6 rIL_projectionUG115_35_35_14_6 330 26 29 1728681 56436807 = (1729252, 56498492) := by decide +kernel
private theorem projectionUG115_35_35_14_6_6 : pluckerChunk 115 35 35 14 150 6 18 cML_projectionUG115_35_35_14_6 rIL_projectionUG115_35_35_14_6 330 26 3 1729252 56498492 = (1729252, 56498492) := by decide +kernel
private theorem projectionUG115_35_35_14_6_7 : pluckerChunk 115 35 35 14 150 6 18 cML_projectionUG115_35_35_14_6 rIL_projectionUG115_35_35_14_6 330 3 0 1729252 56498492 = (1729252, 56498492) := by decide +kernel
theorem projectionUG115_35_35_14_6 : pluckerUGFast 115 35 35 14 150 6 = (1729252, 56498492) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG115_35_35_14_6 root_projectionUG115_35_35_14_6 cm_projectionUG115_35_35_14_6 rl_projectionUG115_35_35_14_6
  rw [show 35 + 150 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_6_0]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_6_1]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_6_2]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_6_3]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_6_4]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_6_5]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_6_6]
  exact projectionUG115_35_35_14_6_7
private def cML_projectionUG115_35_35_14_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327, 329]
private def rIL_projectionUG115_35_35_14_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319]
private theorem cMF_projectionUG115_35_35_14_10 : cFastB 35 35 14 150 35 35 = 330 := by decide +kernel
private theorem root_projectionUG115_35_35_14_10 : Nat.sqrt 330 = 18 := by decide +kernel
private theorem cm_projectionUG115_35_35_14_10 : buildCMid 35 35 14 150 (nmin (115 + 1) 35) 0 = cML_projectionUG115_35_35_14_10 := by decide +kernel
private theorem rl_projectionUG115_35_35_14_10 : buildRInf 10 330 200 1 = rIL_projectionUG115_35_35_14_10 := by decide +kernel
private theorem projectionUG115_35_35_14_10_0 : pluckerChunk 115 35 35 14 150 10 18 cML_projectionUG115_35_35_14_10 rIL_projectionUG115_35_35_14_10 330 26 159 0 0 = (162302, 2084550) := by decide +kernel
private theorem projectionUG115_35_35_14_10_1 : pluckerChunk 115 35 35 14 150 10 18 cML_projectionUG115_35_35_14_10 rIL_projectionUG115_35_35_14_10 330 26 133 162302 2084550 = (788070, 14450970) := by decide +kernel
private theorem projectionUG115_35_35_14_10_2 : pluckerChunk 115 35 35 14 150 10 18 cML_projectionUG115_35_35_14_10 rIL_projectionUG115_35_35_14_10 330 26 107 788070 14450970 = (1257968, 34631559) := by decide +kernel
private theorem projectionUG115_35_35_14_10_3 : pluckerChunk 115 35 35 14 150 10 18 cML_projectionUG115_35_35_14_10 rIL_projectionUG115_35_35_14_10 330 26 81 1257968 34631559 = (1504786, 51473383) := by decide +kernel
private theorem projectionUG115_35_35_14_10_4 : pluckerChunk 115 35 35 14 150 10 18 cML_projectionUG115_35_35_14_10 rIL_projectionUG115_35_35_14_10 330 26 55 1504786 51473383 = (1551107, 55669014) := by decide +kernel
private theorem projectionUG115_35_35_14_10_5 : pluckerChunk 115 35 35 14 150 10 18 cML_projectionUG115_35_35_14_10 rIL_projectionUG115_35_35_14_10 330 26 29 1551107 55669014 = (1551107, 55669014) := by decide +kernel
private theorem projectionUG115_35_35_14_10_6 : pluckerChunk 115 35 35 14 150 10 18 cML_projectionUG115_35_35_14_10 rIL_projectionUG115_35_35_14_10 330 26 3 1551107 55669014 = (1551107, 55669014) := by decide +kernel
private theorem projectionUG115_35_35_14_10_7 : pluckerChunk 115 35 35 14 150 10 18 cML_projectionUG115_35_35_14_10 rIL_projectionUG115_35_35_14_10 330 3 0 1551107 55669014 = (1551107, 55669014) := by decide +kernel
theorem projectionUG115_35_35_14_10 : pluckerUGFast 115 35 35 14 150 10 = (1551107, 55669014) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG115_35_35_14_10 root_projectionUG115_35_35_14_10 cm_projectionUG115_35_35_14_10 rl_projectionUG115_35_35_14_10
  rw [show 35 + 150 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_10_0]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_10_1]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_10_2]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_10_3]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_10_4]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_10_5]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_10_6]
  exact projectionUG115_35_35_14_10_7
private def cML_projectionUG115_35_35_14_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327, 329]
private def rIL_projectionUG115_35_35_14_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308]
private theorem cMF_projectionUG115_35_35_14_11 : cFastB 35 35 14 150 35 35 = 330 := by decide +kernel
private theorem root_projectionUG115_35_35_14_11 : Nat.sqrt 330 = 18 := by decide +kernel
private theorem cm_projectionUG115_35_35_14_11 : buildCMid 35 35 14 150 (nmin (115 + 1) 35) 0 = cML_projectionUG115_35_35_14_11 := by decide +kernel
private theorem rl_projectionUG115_35_35_14_11 : buildRInf 11 330 200 1 = rIL_projectionUG115_35_35_14_11 := by decide +kernel
private theorem projectionUG115_35_35_14_11_0 : pluckerChunk 115 35 35 14 150 11 18 cML_projectionUG115_35_35_14_11 rIL_projectionUG115_35_35_14_11 330 26 159 0 0 = (160573, 2222968) := by decide +kernel
private theorem projectionUG115_35_35_14_11_1 : pluckerChunk 115 35 35 14 150 11 18 cML_projectionUG115_35_35_14_11 rIL_projectionUG115_35_35_14_11 330 26 133 160573 2222968 = (777519, 15096176) := by decide +kernel
private theorem projectionUG115_35_35_14_11_2 : pluckerChunk 115 35 35 14 150 11 18 cML_projectionUG115_35_35_14_11 rIL_projectionUG115_35_35_14_11 330 26 107 777519 15096176 = (1236835, 35389449) := by decide +kernel
private theorem projectionUG115_35_35_14_11_3 : pluckerChunk 115 35 35 14 150 11 18 cML_projectionUG115_35_35_14_11 rIL_projectionUG115_35_35_14_11 330 26 81 1236835 35389449 = (1473071, 51793688) := by decide +kernel
private theorem projectionUG115_35_35_14_11_4 : pluckerChunk 115 35 35 14 150 11 18 cML_projectionUG115_35_35_14_11 rIL_projectionUG115_35_35_14_11 330 26 55 1473071 51793688 = (1512869, 55439316) := by decide +kernel
private theorem projectionUG115_35_35_14_11_5 : pluckerChunk 115 35 35 14 150 11 18 cML_projectionUG115_35_35_14_11 rIL_projectionUG115_35_35_14_11 330 26 29 1512869 55439316 = (1512869, 55439316) := by decide +kernel
private theorem projectionUG115_35_35_14_11_6 : pluckerChunk 115 35 35 14 150 11 18 cML_projectionUG115_35_35_14_11 rIL_projectionUG115_35_35_14_11 330 26 3 1512869 55439316 = (1512869, 55439316) := by decide +kernel
private theorem projectionUG115_35_35_14_11_7 : pluckerChunk 115 35 35 14 150 11 18 cML_projectionUG115_35_35_14_11 rIL_projectionUG115_35_35_14_11 330 3 0 1512869 55439316 = (1512869, 55439316) := by decide +kernel
theorem projectionUG115_35_35_14_11 : pluckerUGFast 115 35 35 14 150 11 = (1512869, 55439316) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG115_35_35_14_11 root_projectionUG115_35_35_14_11 cm_projectionUG115_35_35_14_11 rl_projectionUG115_35_35_14_11
  rw [show 35 + 150 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_11_0]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_11_1]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_11_2]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_11_3]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_11_4]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_11_5]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_11_6]
  exact projectionUG115_35_35_14_11_7
private def cML_projectionUG115_35_35_14_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327, 329]
private def rIL_projectionUG115_35_35_14_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318]
private theorem cMF_projectionUG115_35_35_14_12 : cFastB 35 35 14 150 35 35 = 330 := by decide +kernel
private theorem root_projectionUG115_35_35_14_12 : Nat.sqrt 330 = 18 := by decide +kernel
private theorem cm_projectionUG115_35_35_14_12 : buildCMid 35 35 14 150 (nmin (115 + 1) 35) 0 = cML_projectionUG115_35_35_14_12 := by decide +kernel
private theorem rl_projectionUG115_35_35_14_12 : buildRInf 12 330 200 1 = rIL_projectionUG115_35_35_14_12 := by decide +kernel
private theorem projectionUG115_35_35_14_12_0 : pluckerChunk 115 35 35 14 150 12 18 cML_projectionUG115_35_35_14_12 rIL_projectionUG115_35_35_14_12 330 26 159 0 0 = (158844, 2357928) := by decide +kernel
private theorem projectionUG115_35_35_14_12_1 : pluckerChunk 115 35 35 14 150 12 18 cML_projectionUG115_35_35_14_12 rIL_projectionUG115_35_35_14_12 330 26 133 158844 2357928 = (767169, 15709004) := by decide +kernel
private theorem projectionUG115_35_35_14_12_2 : pluckerChunk 115 35 35 14 150 12 18 cML_projectionUG115_35_35_14_12 rIL_projectionUG115_35_35_14_12 330 26 107 767169 15709004 = (1216475, 36082929) := by decide +kernel
private theorem projectionUG115_35_35_14_12_3 : pluckerChunk 115 35 35 14 150 12 18 cML_projectionUG115_35_35_14_12 rIL_projectionUG115_35_35_14_12 330 26 81 1216475 36082929 = (1442701, 52047285) := by decide +kernel
private theorem projectionUG115_35_35_14_12_4 : pluckerChunk 115 35 35 14 150 12 18 cML_projectionUG115_35_35_14_12 rIL_projectionUG115_35_35_14_12 330 26 55 1442701 52047285 = (1476878, 55211532) := by decide +kernel
private theorem projectionUG115_35_35_14_12_5 : pluckerChunk 115 35 35 14 150 12 18 cML_projectionUG115_35_35_14_12 rIL_projectionUG115_35_35_14_12 330 26 29 1476878 55211532 = (1476878, 55211532) := by decide +kernel
private theorem projectionUG115_35_35_14_12_6 : pluckerChunk 115 35 35 14 150 12 18 cML_projectionUG115_35_35_14_12 rIL_projectionUG115_35_35_14_12 330 26 3 1476878 55211532 = (1476878, 55211532) := by decide +kernel
private theorem projectionUG115_35_35_14_12_7 : pluckerChunk 115 35 35 14 150 12 18 cML_projectionUG115_35_35_14_12 rIL_projectionUG115_35_35_14_12 330 3 0 1476878 55211532 = (1476878, 55211532) := by decide +kernel
theorem projectionUG115_35_35_14_12 : pluckerUGFast 115 35 35 14 150 12 = (1476878, 55211532) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG115_35_35_14_12 root_projectionUG115_35_35_14_12 cm_projectionUG115_35_35_14_12 rl_projectionUG115_35_35_14_12
  rw [show 35 + 150 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_12_0]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_12_1]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_12_2]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_12_3]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_12_4]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_12_5]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_12_6]
  exact projectionUG115_35_35_14_12_7
private def cML_projectionUG115_35_35_14_16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327, 329]
private def rIL_projectionUG115_35_35_14_16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321]
private theorem cMF_projectionUG115_35_35_14_16 : cFastB 35 35 14 150 35 35 = 330 := by decide +kernel
private theorem root_projectionUG115_35_35_14_16 : Nat.sqrt 330 = 18 := by decide +kernel
private theorem cm_projectionUG115_35_35_14_16 : buildCMid 35 35 14 150 (nmin (115 + 1) 35) 0 = cML_projectionUG115_35_35_14_16 := by decide +kernel
private theorem rl_projectionUG115_35_35_14_16 : buildRInf 16 330 200 1 = rIL_projectionUG115_35_35_14_16 := by decide +kernel
private theorem projectionUG115_35_35_14_16_0 : pluckerChunk 115 35 35 14 150 16 18 cML_projectionUG115_35_35_14_16 rIL_projectionUG115_35_35_14_16 330 26 159 0 0 = (151928, 2863188) := by decide +kernel
private theorem projectionUG115_35_35_14_16_1 : pluckerChunk 115 35 35 14 150 16 18 cML_projectionUG115_35_35_14_16 rIL_projectionUG115_35_35_14_16 330 26 133 151928 2863188 = (727083, 17885225) := by decide +kernel
private theorem projectionUG115_35_35_14_16_2 : pluckerChunk 115 35 35 14 150 16 18 cML_projectionUG115_35_35_14_16 rIL_projectionUG115_35_35_14_16 330 26 107 727083 17885225 = (1139157, 38345600) := by decide +kernel
private theorem projectionUG115_35_35_14_16_3 : pluckerChunk 115 35 35 14 150 16 18 cML_projectionUG115_35_35_14_16 rIL_projectionUG115_35_35_14_16 330 26 81 1139157 38345600 = (1328190, 52463140) := by decide +kernel
private theorem projectionUG115_35_35_14_16_4 : pluckerChunk 115 35 35 14 150 16 18 cML_projectionUG115_35_35_14_16 rIL_projectionUG115_35_35_14_16 330 26 55 1328190 52463140 = (1345715, 54151789) := by decide +kernel
private theorem projectionUG115_35_35_14_16_5 : pluckerChunk 115 35 35 14 150 16 18 cML_projectionUG115_35_35_14_16 rIL_projectionUG115_35_35_14_16 330 26 29 1345715 54151789 = (1345715, 54151789) := by decide +kernel
private theorem projectionUG115_35_35_14_16_6 : pluckerChunk 115 35 35 14 150 16 18 cML_projectionUG115_35_35_14_16 rIL_projectionUG115_35_35_14_16 330 26 3 1345715 54151789 = (1345715, 54151789) := by decide +kernel
private theorem projectionUG115_35_35_14_16_7 : pluckerChunk 115 35 35 14 150 16 18 cML_projectionUG115_35_35_14_16 rIL_projectionUG115_35_35_14_16 330 3 0 1345715 54151789 = (1345715, 54151789) := by decide +kernel
theorem projectionUG115_35_35_14_16 : pluckerUGFast 115 35 35 14 150 16 = (1345715, 54151789) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG115_35_35_14_16 root_projectionUG115_35_35_14_16 cm_projectionUG115_35_35_14_16 rl_projectionUG115_35_35_14_16
  rw [show 35 + 150 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_16_0]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_16_1]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_16_2]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_16_3]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_16_4]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_16_5]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, projectionUG115_35_35_14_16_6]
  exact projectionUG115_35_35_14_16_7
theorem projectionStats118_34_34_12 : triStatsFast 118 34 34 12 = (30498, 2049944, 646984) := by decide +kernel

private theorem projectionRank86_118_34_34_12_0 : triRankChunk 86 34 34 12 70 49 0 = 250886 := by decide +kernel
private theorem projectionRank86_118_34_34_12_1 : triRankChunk 86 34 34 12 49 0 250886 = 771445 := by decide +kernel
theorem projectionRank86_118_34_34_12 : triRankFastB 86 118 34 34 12 = 771445 := by
  apply triRankFastB_of_chunk
  rw [show 118 + 1 = 70 + 49 by decide, triRankChunk_add, Nat.zero_add, projectionRank86_118_34_34_12_0]
  exact projectionRank86_118_34_34_12_1
private def cML_projectionUG118_34_34_12_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 233, 244, 254, 263, 271, 278, 284, 289, 293, 296, 298]
private def rIL_projectionUG118_34_34_12_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292]
private theorem cMF_projectionUG118_34_34_12_8 : cFastB 34 34 12 152 34 34 = 299 := by decide +kernel
private theorem root_projectionUG118_34_34_12_8 : Nat.sqrt 299 = 17 := by decide +kernel
private theorem cm_projectionUG118_34_34_12_8 : buildCMid 34 34 12 152 (nmin (118 + 1) 34) 0 = cML_projectionUG118_34_34_12_8 := by decide +kernel
private theorem rl_projectionUG118_34_34_12_8 : buildRInf 8 299 200 1 = rIL_projectionUG118_34_34_12_8 := by decide +kernel
private theorem projectionUG118_34_34_12_8_0 : pluckerChunk 118 34 34 12 152 8 17 cML_projectionUG118_34_34_12_8 rIL_projectionUG118_34_34_12_8 299 26 160 0 0 = (170947, 1853431) := by decide +kernel
private theorem projectionUG118_34_34_12_8_1 : pluckerChunk 118 34 34 12 152 8 17 cML_projectionUG118_34_34_12_8 rIL_projectionUG118_34_34_12_8 299 26 134 170947 1853431 = (784676, 13082606) := by decide +kernel
private theorem projectionUG118_34_34_12_8_2 : pluckerChunk 118 34 34 12 152 8 17 cML_projectionUG118_34_34_12_8 rIL_projectionUG118_34_34_12_8 299 26 108 784676 13082606 = (1247359, 32398331) := by decide +kernel
private theorem projectionUG118_34_34_12_8_3 : pluckerChunk 118 34 34 12 152 8 17 cML_projectionUG118_34_34_12_8 rIL_projectionUG118_34_34_12_8 299 26 82 1247359 32398331 = (1507918, 49901700) := by decide +kernel
private theorem projectionUG118_34_34_12_8_4 : pluckerChunk 118 34 34 12 152 8 17 cML_projectionUG118_34_34_12_8 rIL_projectionUG118_34_34_12_8 299 26 56 1507918 49901700 = (1575638, 56019707) := by decide +kernel
private theorem projectionUG118_34_34_12_8_5 : pluckerChunk 118 34 34 12 152 8 17 cML_projectionUG118_34_34_12_8 rIL_projectionUG118_34_34_12_8 299 26 30 1575638 56019707 = (1575759, 56033473) := by decide +kernel
private theorem projectionUG118_34_34_12_8_6 : pluckerChunk 118 34 34 12 152 8 17 cML_projectionUG118_34_34_12_8 rIL_projectionUG118_34_34_12_8 299 26 4 1575759 56033473 = (1575759, 56033473) := by decide +kernel
private theorem projectionUG118_34_34_12_8_7 : pluckerChunk 118 34 34 12 152 8 17 cML_projectionUG118_34_34_12_8 rIL_projectionUG118_34_34_12_8 299 4 0 1575759 56033473 = (1575759, 56033473) := by decide +kernel
theorem projectionUG118_34_34_12_8 : pluckerUGFast 118 34 34 12 152 8 = (1575759, 56033473) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG118_34_34_12_8 root_projectionUG118_34_34_12_8 cm_projectionUG118_34_34_12_8 rl_projectionUG118_34_34_12_8
  rw [show 34 + 152 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_8_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_8_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_8_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_8_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_8_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_8_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_8_6]
  exact projectionUG118_34_34_12_8_7
private def cML_projectionUG118_34_34_12_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 233, 244, 254, 263, 271, 278, 284, 289, 293, 296, 298]
private def rIL_projectionUG118_34_34_12_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285]
private theorem cMF_projectionUG118_34_34_12_9 : cFastB 34 34 12 152 34 34 = 299 := by decide +kernel
private theorem root_projectionUG118_34_34_12_9 : Nat.sqrt 299 = 17 := by decide +kernel
private theorem cm_projectionUG118_34_34_12_9 : buildCMid 34 34 12 152 (nmin (118 + 1) 34) 0 = cML_projectionUG118_34_34_12_9 := by decide +kernel
private theorem rl_projectionUG118_34_34_12_9 : buildRInf 9 299 200 1 = rIL_projectionUG118_34_34_12_9 := by decide +kernel
private theorem projectionUG118_34_34_12_9_0 : pluckerChunk 118 34 34 12 152 9 17 cML_projectionUG118_34_34_12_9 rIL_projectionUG118_34_34_12_9 299 26 160 0 0 = (169218, 2003952) := by decide +kernel
private theorem projectionUG118_34_34_12_9_1 : pluckerChunk 118 34 34 12 152 9 17 cML_projectionUG118_34_34_12_9 rIL_projectionUG118_34_34_12_9 299 26 134 169218 2003952 = (774439, 13772557) := by decide +kernel
private theorem projectionUG118_34_34_12_9_2 : pluckerChunk 118 34 34 12 152 9 17 cML_projectionUG118_34_34_12_9 rIL_projectionUG118_34_34_12_9 299 26 108 774439 13772557 = (1226800, 33259830) := by decide +kernel
private theorem projectionUG118_34_34_12_9_3 : pluckerChunk 118 34 34 12 152 9 17 cML_projectionUG118_34_34_12_9 rIL_projectionUG118_34_34_12_9 299 26 82 1226800 33259830 = (1477037, 50398003) := by decide +kernel
private theorem projectionUG118_34_34_12_9_4 : pluckerChunk 118 34 34 12 152 9 17 cML_projectionUG118_34_34_12_9 rIL_projectionUG118_34_34_12_9 299 26 56 1477037 50398003 = (1536590, 55842313) := by decide +kernel
private theorem projectionUG118_34_34_12_9_5 : pluckerChunk 118 34 34 12 152 9 17 cML_projectionUG118_34_34_12_9 rIL_projectionUG118_34_34_12_9 299 26 30 1536590 55842313 = (1536604, 55843938) := by decide +kernel
private theorem projectionUG118_34_34_12_9_6 : pluckerChunk 118 34 34 12 152 9 17 cML_projectionUG118_34_34_12_9 rIL_projectionUG118_34_34_12_9 299 26 4 1536604 55843938 = (1536604, 55843938) := by decide +kernel
private theorem projectionUG118_34_34_12_9_7 : pluckerChunk 118 34 34 12 152 9 17 cML_projectionUG118_34_34_12_9 rIL_projectionUG118_34_34_12_9 299 4 0 1536604 55843938 = (1536604, 55843938) := by decide +kernel
theorem projectionUG118_34_34_12_9 : pluckerUGFast 118 34 34 12 152 9 = (1536604, 55843938) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG118_34_34_12_9 root_projectionUG118_34_34_12_9 cm_projectionUG118_34_34_12_9 rl_projectionUG118_34_34_12_9
  rw [show 34 + 152 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_9_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_9_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_9_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_9_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_9_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_9_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_9_6]
  exact projectionUG118_34_34_12_9_7
private def cML_projectionUG118_34_34_12_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 233, 244, 254, 263, 271, 278, 284, 289, 293, 296, 298]
private def rIL_projectionUG118_34_34_12_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295]
private theorem cMF_projectionUG118_34_34_12_12 : cFastB 34 34 12 152 34 34 = 299 := by decide +kernel
private theorem root_projectionUG118_34_34_12_12 : Nat.sqrt 299 = 17 := by decide +kernel
private theorem cm_projectionUG118_34_34_12_12 : buildCMid 34 34 12 152 (nmin (118 + 1) 34) 0 = cML_projectionUG118_34_34_12_12 := by decide +kernel
private theorem rl_projectionUG118_34_34_12_12 : buildRInf 12 299 200 1 = rIL_projectionUG118_34_34_12_12 := by decide +kernel
private theorem projectionUG118_34_34_12_12_0 : pluckerChunk 118 34 34 12 152 12 17 cML_projectionUG118_34_34_12_12 rIL_projectionUG118_34_34_12_12 299 26 160 0 0 = (164031, 2434767) := by decide +kernel
private theorem projectionUG118_34_34_12_12_1 : pluckerChunk 118 34 34 12 152 12 17 cML_projectionUG118_34_34_12_12 rIL_projectionUG118_34_34_12_12 299 26 134 164031 2434767 = (744913, 15646888) := by decide +kernel
private theorem projectionUG118_34_34_12_12_2 : pluckerChunk 118 34 34 12 152 12 17 cML_projectionUG118_34_34_12_12 rIL_projectionUG118_34_34_12_12 299 26 108 744913 15646888 = (1169272, 35456951) := by decide +kernel
private theorem projectionUG118_34_34_12_12_3 : pluckerChunk 118 34 34 12 152 12 17 cML_projectionUG118_34_34_12_12 rIL_projectionUG118_34_34_12_12 299 26 82 1169272 35456951 = (1391507, 51461810) := by decide +kernel
private theorem projectionUG118_34_34_12_12_4 : pluckerChunk 118 34 34 12 152 12 17 cML_projectionUG118_34_34_12_12 rIL_projectionUG118_34_34_12_12 299 26 56 1391507 51461810 = (1431558, 55239599) := by decide +kernel
private theorem projectionUG118_34_34_12_12_5 : pluckerChunk 118 34 34 12 152 12 17 cML_projectionUG118_34_34_12_12 rIL_projectionUG118_34_34_12_12 299 26 30 1431558 55239599 = (1431558, 55239599) := by decide +kernel
private theorem projectionUG118_34_34_12_12_6 : pluckerChunk 118 34 34 12 152 12 17 cML_projectionUG118_34_34_12_12 rIL_projectionUG118_34_34_12_12 299 26 4 1431558 55239599 = (1431558, 55239599) := by decide +kernel
private theorem projectionUG118_34_34_12_12_7 : pluckerChunk 118 34 34 12 152 12 17 cML_projectionUG118_34_34_12_12 rIL_projectionUG118_34_34_12_12 299 4 0 1431558 55239599 = (1431558, 55239599) := by decide +kernel
theorem projectionUG118_34_34_12_12 : pluckerUGFast 118 34 34 12 152 12 = (1431558, 55239599) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG118_34_34_12_12 root_projectionUG118_34_34_12_12 cm_projectionUG118_34_34_12_12 rl_projectionUG118_34_34_12_12
  rw [show 34 + 152 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_12_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_12_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_12_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_12_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_12_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_12_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_12_6]
  exact projectionUG118_34_34_12_12_7
private def cML_projectionUG118_34_34_12_17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 233, 244, 254, 263, 271, 278, 284, 289, 293, 296, 298]
private def rIL_projectionUG118_34_34_12_17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297]
private theorem cMF_projectionUG118_34_34_12_17 : cFastB 34 34 12 152 34 34 = 299 := by decide +kernel
private theorem root_projectionUG118_34_34_12_17 : Nat.sqrt 299 = 17 := by decide +kernel
private theorem cm_projectionUG118_34_34_12_17 : buildCMid 34 34 12 152 (nmin (118 + 1) 34) 0 = cML_projectionUG118_34_34_12_17 := by decide +kernel
private theorem rl_projectionUG118_34_34_12_17 : buildRInf 17 299 200 1 = rIL_projectionUG118_34_34_12_17 := by decide +kernel
private theorem projectionUG118_34_34_12_17_0 : pluckerChunk 118 34 34 12 152 17 17 cML_projectionUG118_34_34_12_17 rIL_projectionUG118_34_34_12_17 299 26 160 0 0 = (155386, 3083632) := by decide +kernel
private theorem projectionUG118_34_34_12_17_1 : pluckerChunk 118 34 34 12 152 17 17 cML_projectionUG118_34_34_12_17 rIL_projectionUG118_34_34_12_17 299 26 134 155386 3083632 = (698459, 18230792) := by decide +kernel
private theorem projectionUG118_34_34_12_17_2 : pluckerChunk 118 34 34 12 152 17 17 cML_projectionUG118_34_34_12_17 rIL_projectionUG118_34_34_12_17 299 26 108 698459 18230792 = (1081764, 38129437) := by decide +kernel
private theorem projectionUG118_34_34_12_17_3 : pluckerChunk 118 34 34 12 152 17 17 cML_projectionUG118_34_34_12_17 rIL_projectionUG118_34_34_12_17 299 26 82 1081764 38129437 = (1262950, 52088278) := by decide +kernel
private theorem projectionUG118_34_34_12_17_4 : pluckerChunk 118 34 34 12 152 17 17 cML_projectionUG118_34_34_12_17 rIL_projectionUG118_34_34_12_17 299 26 56 1262950 52088278 = (1282124, 53982251) := by decide +kernel
private theorem projectionUG118_34_34_12_17_5 : pluckerChunk 118 34 34 12 152 17 17 cML_projectionUG118_34_34_12_17 rIL_projectionUG118_34_34_12_17 299 26 30 1282124 53982251 = (1282124, 53982251) := by decide +kernel
private theorem projectionUG118_34_34_12_17_6 : pluckerChunk 118 34 34 12 152 17 17 cML_projectionUG118_34_34_12_17 rIL_projectionUG118_34_34_12_17 299 26 4 1282124 53982251 = (1282124, 53982251) := by decide +kernel
private theorem projectionUG118_34_34_12_17_7 : pluckerChunk 118 34 34 12 152 17 17 cML_projectionUG118_34_34_12_17 rIL_projectionUG118_34_34_12_17 299 4 0 1282124 53982251 = (1282124, 53982251) := by decide +kernel
theorem projectionUG118_34_34_12_17 : pluckerUGFast 118 34 34 12 152 17 = (1282124, 53982251) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG118_34_34_12_17 root_projectionUG118_34_34_12_17 cm_projectionUG118_34_34_12_17 rl_projectionUG118_34_34_12_17
  rw [show 34 + 152 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_17_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_17_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_17_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_17_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_17_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_17_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, projectionUG118_34_34_12_17_6]
  exact projectionUG118_34_34_12_17_7
theorem projectionStats119_32_32_11 : triStatsFast 119 32 32 11 = (27456, 1846394, 546788) := by decide +kernel

private theorem projectionRank87_119_32_32_11_0 : triRankChunk 87 32 32 11 70 50 0 = 217712 := by decide +kernel
private theorem projectionRank87_119_32_32_11_1 : triRankChunk 87 32 32 11 50 0 217712 = 713790 := by decide +kernel
theorem projectionRank87_119_32_32_11 : triRankFastB 87 119 32 32 11 = 713790 := by
  apply triRankFastB_of_chunk
  rw [show 119 + 1 = 70 + 50 by decide, triRankChunk_add, Nat.zero_add, projectionRank87_119_32_32_11_0]
  exact projectionRank87_119_32_32_11_1
private def cML_projectionUG119_32_32_11_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_projectionUG119_32_32_11_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255]
private theorem cMF_projectionUG119_32_32_11_10 : cFastB 32 32 11 151 32 32 = 264 := by decide +kernel
private theorem root_projectionUG119_32_32_11_10 : Nat.sqrt 264 = 16 := by decide +kernel
private theorem cm_projectionUG119_32_32_11_10 : buildCMid 32 32 11 151 (nmin (119 + 1) 32) 0 = cML_projectionUG119_32_32_11_10 := by decide +kernel
private theorem rl_projectionUG119_32_32_11_10 : buildRInf 10 264 200 1 = rIL_projectionUG119_32_32_11_10 := by decide +kernel
private theorem projectionUG119_32_32_11_10_0 : pluckerChunk 119 32 32 11 151 10 16 cML_projectionUG119_32_32_11_10 rIL_projectionUG119_32_32_11_10 264 26 157 0 0 = (168915, 2171080) := by decide +kernel
private theorem projectionUG119_32_32_11_10_1 : pluckerChunk 119 32 32 11 151 10 16 cML_projectionUG119_32_32_11_10 rIL_projectionUG119_32_32_11_10 264 26 131 168915 2171080 = (712487, 13999174) := by decide +kernel
private theorem projectionUG119_32_32_11_10_2 : pluckerChunk 119 32 32 11 151 10 16 cML_projectionUG119_32_32_11_10 rIL_projectionUG119_32_32_11_10 264 26 105 712487 13999174 = (1103475, 32100218) := by decide +kernel
private theorem projectionUG119_32_32_11_10_3 : pluckerChunk 119 32 32 11 151 10 16 cML_projectionUG119_32_32_11_10 rIL_projectionUG119_32_32_11_10 264 26 79 1103475 32100218 = (1315999, 47332318) := by decide +kernel
private theorem projectionUG119_32_32_11_10_4 : pluckerChunk 119 32 32 11 151 10 16 cML_projectionUG119_32_32_11_10 rIL_projectionUG119_32_32_11_10 264 26 53 1315999 47332318 = (1361719, 51639594) := by decide +kernel
private theorem projectionUG119_32_32_11_10_5 : pluckerChunk 119 32 32 11 151 10 16 cML_projectionUG119_32_32_11_10 rIL_projectionUG119_32_32_11_10 264 26 27 1361719 51639594 = (1361719, 51639594) := by decide +kernel
private theorem projectionUG119_32_32_11_10_6 : pluckerChunk 119 32 32 11 151 10 16 cML_projectionUG119_32_32_11_10 rIL_projectionUG119_32_32_11_10 264 26 1 1361719 51639594 = (1361719, 51639594) := by decide +kernel
private theorem projectionUG119_32_32_11_10_7 : pluckerChunk 119 32 32 11 151 10 16 cML_projectionUG119_32_32_11_10 rIL_projectionUG119_32_32_11_10 264 1 0 1361719 51639594 = (1361719, 51639594) := by decide +kernel
theorem projectionUG119_32_32_11_10 : pluckerUGFast 119 32 32 11 151 10 = (1361719, 51639594) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG119_32_32_11_10 root_projectionUG119_32_32_11_10 cm_projectionUG119_32_32_11_10 rl_projectionUG119_32_32_11_10
  rw [show 32 + 151 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_32_32_11_10_0]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_32_32_11_10_1]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_32_32_11_10_2]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_32_32_11_10_3]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_32_32_11_10_4]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_32_32_11_10_5]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_32_32_11_10_6]
  exact projectionUG119_32_32_11_10_7
private def cML_projectionUG119_32_32_11_21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_projectionUG119_32_32_11_21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243]
private theorem cMF_projectionUG119_32_32_11_21 : cFastB 32 32 11 151 32 32 = 264 := by decide +kernel
private theorem root_projectionUG119_32_32_11_21 : Nat.sqrt 264 = 16 := by decide +kernel
private theorem cm_projectionUG119_32_32_11_21 : buildCMid 32 32 11 151 (nmin (119 + 1) 32) 0 = cML_projectionUG119_32_32_11_21 := by decide +kernel
private theorem rl_projectionUG119_32_32_11_21 : buildRInf 21 264 200 1 = rIL_projectionUG119_32_32_11_21 := by decide +kernel
private theorem projectionUG119_32_32_11_21_0 : pluckerChunk 119 32 32 11 151 21 16 cML_projectionUG119_32_32_11_21 rIL_projectionUG119_32_32_11_21 264 26 157 0 0 = (149929, 3576814) := by decide +kernel
private theorem projectionUG119_32_32_11_21_1 : pluckerChunk 119 32 32 11 151 21 16 cML_projectionUG119_32_32_11_21 rIL_projectionUG119_32_32_11_21 264 26 131 149929 3576814 = (618705, 19047912) := by decide +kernel
private theorem projectionUG119_32_32_11_21_2 : pluckerChunk 119 32 32 11 151 21 16 cML_projectionUG119_32_32_11_21 rIL_projectionUG119_32_32_11_21 264 26 105 618705 19047912 = (931017, 37043474) := by decide +kernel
private theorem projectionUG119_32_32_11_21_3 : pluckerChunk 119 32 32 11 151 21 16 cML_projectionUG119_32_32_11_21 rIL_projectionUG119_32_32_11_21 264 26 79 931017 37043474 = (1064946, 48085591) := by decide +kernel
private theorem projectionUG119_32_32_11_21_4 : pluckerChunk 119 32 32 11 151 21 16 cML_projectionUG119_32_32_11_21 rIL_projectionUG119_32_32_11_21 264 26 53 1064946 48085591 = (1073010, 48923485) := by decide +kernel
private theorem projectionUG119_32_32_11_21_5 : pluckerChunk 119 32 32 11 151 21 16 cML_projectionUG119_32_32_11_21 rIL_projectionUG119_32_32_11_21 264 26 27 1073010 48923485 = (1073010, 48923485) := by decide +kernel
private theorem projectionUG119_32_32_11_21_6 : pluckerChunk 119 32 32 11 151 21 16 cML_projectionUG119_32_32_11_21 rIL_projectionUG119_32_32_11_21 264 26 1 1073010 48923485 = (1073010, 48923485) := by decide +kernel
private theorem projectionUG119_32_32_11_21_7 : pluckerChunk 119 32 32 11 151 21 16 cML_projectionUG119_32_32_11_21 rIL_projectionUG119_32_32_11_21 264 1 0 1073010 48923485 = (1073010, 48923485) := by decide +kernel
theorem projectionUG119_32_32_11_21 : pluckerUGFast 119 32 32 11 151 21 = (1073010, 48923485) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG119_32_32_11_21 root_projectionUG119_32_32_11_21 cm_projectionUG119_32_32_11_21 rl_projectionUG119_32_32_11_21
  rw [show 32 + 151 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_32_32_11_21_0]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_32_32_11_21_1]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_32_32_11_21_2]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_32_32_11_21_3]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_32_32_11_21_4]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_32_32_11_21_5]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, projectionUG119_32_32_11_21_6]
  exact projectionUG119_32_32_11_21_7

end Koala7000.MiddleBanks
