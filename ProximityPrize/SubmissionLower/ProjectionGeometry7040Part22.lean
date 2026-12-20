import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part21
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats130_38_38_13 : triStatsFast 130 38 38 13 = (40768, 3024021, 962234) := by decide +kernel

private theorem projectionRank95_130_38_38_13_0 : triRankChunk 95 38 38 13 70 61 0 = 277991 := by decide +kernel
private theorem projectionRank95_130_38_38_13_1 : triRankChunk 95 38 38 13 61 0 277991 = 1139680 := by decide +kernel
theorem projectionRank95_130_38_38_13 : triRankFastB 95 130 38 38 13 = 1139680 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 70 + 61 by decide, triRankChunk_add, Nat.zero_add, projectionRank95_130_38_38_13_0]
  exact projectionRank95_130_38_38_13_1
private def cML_projectionUG130_38_38_13_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 273, 286, 298, 309, 319, 328, 336, 343, 349, 354, 358, 361, 363]
private def rIL_projectionUG130_38_38_13_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342]
private theorem cMF_projectionUG130_38_38_13_12 : cFastB 38 38 13 168 38 38 = 364 := by decide +kernel
private theorem root_projectionUG130_38_38_13_12 : Nat.sqrt 364 = 19 := by decide +kernel
private theorem cm_projectionUG130_38_38_13_12 : buildCMid 38 38 13 168 (nmin (130 + 1) 38) 0 = cML_projectionUG130_38_38_13_12 := by decide +kernel
private theorem rl_projectionUG130_38_38_13_12 : buildRInf 12 364 200 1 = rIL_projectionUG130_38_38_13_12 := by decide +kernel
private theorem projectionUG130_38_38_13_12_0 : pluckerChunk 130 38 38 13 168 12 19 cML_projectionUG130_38_38_13_12 rIL_projectionUG130_38_38_13_12 364 26 180 0 0 = (184779, 2742123) := by decide +kernel
private theorem projectionUG130_38_38_13_12_1 : pluckerChunk 130 38 38 13 168 12 19 cML_projectionUG130_38_38_13_12 rIL_projectionUG130_38_38_13_12 364 26 154 184779 2742123 = (955693, 18905118) := by decide +kernel
private theorem projectionUG130_38_38_13_12_2 : pluckerChunk 130 38 38 13 168 12 19 cML_projectionUG130_38_38_13_12 rIL_projectionUG130_38_38_13_12 364 26 128 955693 18905118 = (1601013, 46834162) := by decide +kernel
private theorem projectionUG130_38_38_13_12_3 : pluckerChunk 130 38 38 13 168 12 19 cML_projectionUG130_38_38_13_12 rIL_projectionUG130_38_38_13_12 364 26 102 1601013 46834162 = (2000269, 74363014) := by decide +kernel
private theorem projectionUG130_38_38_13_12_4 : pluckerChunk 130 38 38 13 168 12 19 cML_projectionUG130_38_38_13_12 rIL_projectionUG130_38_38_13_12 364 26 76 2000269 74363014 = (2154757, 88825509) := by decide +kernel
private theorem projectionUG130_38_38_13_12_5 : pluckerChunk 130 38 38 13 168 12 19 cML_projectionUG130_38_38_13_12 rIL_projectionUG130_38_38_13_12 364 26 50 2154757 88825509 = (2161194, 89571371) := by decide +kernel
private theorem projectionUG130_38_38_13_12_6 : pluckerChunk 130 38 38 13 168 12 19 cML_projectionUG130_38_38_13_12 rIL_projectionUG130_38_38_13_12 364 26 24 2161194 89571371 = (2161194, 89571371) := by decide +kernel
private theorem projectionUG130_38_38_13_12_7 : pluckerChunk 130 38 38 13 168 12 19 cML_projectionUG130_38_38_13_12 rIL_projectionUG130_38_38_13_12 364 24 0 2161194 89571371 = (2161194, 89571371) := by decide +kernel
theorem projectionUG130_38_38_13_12 : pluckerUGFast 130 38 38 13 168 12 = (2161194, 89571371) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG130_38_38_13_12 root_projectionUG130_38_38_13_12 cm_projectionUG130_38_38_13_12 rl_projectionUG130_38_38_13_12
  rw [show 38 + 168 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, projectionUG130_38_38_13_12_0]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, projectionUG130_38_38_13_12_1]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, projectionUG130_38_38_13_12_2]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, projectionUG130_38_38_13_12_3]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, projectionUG130_38_38_13_12_4]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, projectionUG130_38_38_13_12_5]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, projectionUG130_38_38_13_12_6]
  exact projectionUG130_38_38_13_12_7
private def cML_projectionUG130_38_38_13_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 273, 286, 298, 309, 319, 328, 336, 343, 349, 354, 358, 361, 363]
private def rIL_projectionUG130_38_38_13_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352]
private theorem cMF_projectionUG130_38_38_13_13 : cFastB 38 38 13 168 38 38 = 364 := by decide +kernel
private theorem root_projectionUG130_38_38_13_13 : Nat.sqrt 364 = 19 := by decide +kernel
private theorem cm_projectionUG130_38_38_13_13 : buildCMid 38 38 13 168 (nmin (130 + 1) 38) 0 = cML_projectionUG130_38_38_13_13 := by decide +kernel
private theorem rl_projectionUG130_38_38_13_13 : buildRInf 13 364 200 1 = rIL_projectionUG130_38_38_13_13 := by decide +kernel
private theorem projectionUG130_38_38_13_13_0 : pluckerChunk 130 38 38 13 168 13 19 cML_projectionUG130_38_38_13_13 rIL_projectionUG130_38_38_13_13 364 26 180 0 0 = (183050, 2899560) := by decide +kernel
private theorem projectionUG130_38_38_13_13_1 : pluckerChunk 130 38 38 13 168 13 19 cML_projectionUG130_38_38_13_13 rIL_projectionUG130_38_38_13_13 364 26 154 183050 2899560 = (945047, 19683123) := by decide +kernel
private theorem projectionUG130_38_38_13_13_2 : pluckerChunk 130 38 38 13 168 13 19 cML_projectionUG130_38_38_13_13 rIL_projectionUG130_38_38_13_13 364 26 128 945047 19683123 = (1579473, 47871985) := by decide +kernel
private theorem projectionUG130_38_38_13_13_3 : pluckerChunk 130 38 38 13 168 13 19 cML_projectionUG130_38_38_13_13 rIL_projectionUG130_38_38_13_13 364 26 102 1579473 47871985 = (1967835, 75094167) := by decide +kernel
private theorem projectionUG130_38_38_13_13_4 : pluckerChunk 130 38 38 13 168 13 19 cML_projectionUG130_38_38_13_13 rIL_projectionUG130_38_38_13_13 364 26 76 1967835 75094167 = (2111918, 88734056) := by decide +kernel
private theorem projectionUG130_38_38_13_13_5 : pluckerChunk 130 38 38 13 168 13 19 cML_projectionUG130_38_38_13_13 rIL_projectionUG130_38_38_13_13 364 26 50 2111918 88734056 = (2116503, 89271115) := by decide +kernel
private theorem projectionUG130_38_38_13_13_6 : pluckerChunk 130 38 38 13 168 13 19 cML_projectionUG130_38_38_13_13 rIL_projectionUG130_38_38_13_13 364 26 24 2116503 89271115 = (2116503, 89271115) := by decide +kernel
private theorem projectionUG130_38_38_13_13_7 : pluckerChunk 130 38 38 13 168 13 19 cML_projectionUG130_38_38_13_13 rIL_projectionUG130_38_38_13_13 364 24 0 2116503 89271115 = (2116503, 89271115) := by decide +kernel
theorem projectionUG130_38_38_13_13 : pluckerUGFast 130 38 38 13 168 13 = (2116503, 89271115) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG130_38_38_13_13 root_projectionUG130_38_38_13_13 cm_projectionUG130_38_38_13_13 rl_projectionUG130_38_38_13_13
  rw [show 38 + 168 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, projectionUG130_38_38_13_13_0]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, projectionUG130_38_38_13_13_1]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, projectionUG130_38_38_13_13_2]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, projectionUG130_38_38_13_13_3]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, projectionUG130_38_38_13_13_4]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, projectionUG130_38_38_13_13_5]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, projectionUG130_38_38_13_13_6]
  exact projectionUG130_38_38_13_13_7
theorem projectionStats131_40_40_15 : triStatsFast 131 40 40 15 = (46592, 3501576, 1172880) := by decide +kernel

private theorem projectionRank96_131_40_40_15_0 : triRankChunk 96 40 40 15 70 62 0 = 324180 := by decide +kernel
private theorem projectionRank96_131_40_40_15_1 : triRankChunk 96 40 40 15 62 0 324180 = 1310035 := by decide +kernel
theorem projectionRank96_131_40_40_15 : triRankFastB 96 131 40 40 15 = 1310035 := by
  apply triRankFastB_of_chunk
  rw [show 131 + 1 = 70 + 62 by decide, triRankChunk_add, Nat.zero_add, projectionRank96_131_40_40_15_0]
  exact projectionRank96_131_40_40_15_1
private def cML_projectionUG131_40_40_15_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 311, 325, 338, 350, 361, 371, 380, 388, 395, 401, 406, 410, 413, 415]
private def rIL_projectionUG131_40_40_15_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411]
private theorem cMF_projectionUG131_40_40_15_10 : cFastB 40 40 15 171 40 40 = 416 := by decide +kernel
private theorem root_projectionUG131_40_40_15_10 : Nat.sqrt 416 = 20 := by decide +kernel
private theorem cm_projectionUG131_40_40_15_10 : buildCMid 40 40 15 171 (nmin (131 + 1) 40) 0 = cML_projectionUG131_40_40_15_10 := by decide +kernel
private theorem rl_projectionUG131_40_40_15_10 : buildRInf 10 416 200 1 = rIL_projectionUG131_40_40_15_10 := by decide +kernel
private theorem projectionUG131_40_40_15_10_0 : pluckerChunk 131 40 40 15 171 10 20 cML_projectionUG131_40_40_15_10 rIL_projectionUG131_40_40_15_10 416 26 185 0 0 = (189966, 2439030) := by decide +kernel
private theorem projectionUG131_40_40_15_10_1 : pluckerChunk 131 40 40 15 171 10 20 cML_projectionUG131_40_40_15_10 rIL_projectionUG131_40_40_15_10 416 26 159 189966 2439030 = (1064631, 18022374) := by decide +kernel
private theorem projectionUG131_40_40_15_10_2 : pluckerChunk 131 40 40 15 171 10 20 cML_projectionUG131_40_40_15_10 rIL_projectionUG131_40_40_15_10 416 26 133 1064631 18022374 = (1853728, 48401700) := by decide +kernel
private theorem projectionUG131_40_40_15_10_3 : pluckerChunk 131 40 40 15 171 10 20 cML_projectionUG131_40_40_15_10 rIL_projectionUG131_40_40_15_10 416 26 107 1853728 48401700 = (2361638, 81005830) := by decide +kernel
private theorem projectionUG131_40_40_15_10_4 : pluckerChunk 131 40 40 15 171 10 20 cML_projectionUG131_40_40_15_10 rIL_projectionUG131_40_40_15_10 416 26 81 2361638 81005830 = (2588742, 101253090) := by decide +kernel
private theorem projectionUG131_40_40_15_10_5 : pluckerChunk 131 40 40 15 171 10 20 cML_projectionUG131_40_40_15_10 rIL_projectionUG131_40_40_15_10 416 26 55 2588742 101253090 = (2610693, 103694724) := by decide +kernel
private theorem projectionUG131_40_40_15_10_6 : pluckerChunk 131 40 40 15 171 10 20 cML_projectionUG131_40_40_15_10 rIL_projectionUG131_40_40_15_10 416 26 29 2610693 103694724 = (2610693, 103694724) := by decide +kernel
private theorem projectionUG131_40_40_15_10_7 : pluckerChunk 131 40 40 15 171 10 20 cML_projectionUG131_40_40_15_10 rIL_projectionUG131_40_40_15_10 416 26 3 2610693 103694724 = (2610693, 103694724) := by decide +kernel
private theorem projectionUG131_40_40_15_10_8 : pluckerChunk 131 40 40 15 171 10 20 cML_projectionUG131_40_40_15_10 rIL_projectionUG131_40_40_15_10 416 3 0 2610693 103694724 = (2610693, 103694724) := by decide +kernel
theorem projectionUG131_40_40_15_10 : pluckerUGFast 131 40 40 15 171 10 = (2610693, 103694724) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG131_40_40_15_10 root_projectionUG131_40_40_15_10 cm_projectionUG131_40_40_15_10 rl_projectionUG131_40_40_15_10
  rw [show 40 + 171 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, projectionUG131_40_40_15_10_0]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, projectionUG131_40_40_15_10_1]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, projectionUG131_40_40_15_10_2]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, projectionUG131_40_40_15_10_3]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, projectionUG131_40_40_15_10_4]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, projectionUG131_40_40_15_10_5]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, projectionUG131_40_40_15_10_6]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, projectionUG131_40_40_15_10_7]
  exact projectionUG131_40_40_15_10_8
private def cML_projectionUG131_40_40_15_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 311, 325, 338, 350, 361, 371, 380, 388, 395, 401, 406, 410, 413, 415]
private def rIL_projectionUG131_40_40_15_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402]
private theorem cMF_projectionUG131_40_40_15_11 : cFastB 40 40 15 171 40 40 = 416 := by decide +kernel
private theorem root_projectionUG131_40_40_15_11 : Nat.sqrt 416 = 20 := by decide +kernel
private theorem cm_projectionUG131_40_40_15_11 : buildCMid 40 40 15 171 (nmin (131 + 1) 40) 0 = cML_projectionUG131_40_40_15_11 := by decide +kernel
private theorem rl_projectionUG131_40_40_15_11 : buildRInf 11 416 200 1 = rIL_projectionUG131_40_40_15_11 := by decide +kernel
private theorem projectionUG131_40_40_15_11_0 : pluckerChunk 131 40 40 15 171 11 20 cML_projectionUG131_40_40_15_11 rIL_projectionUG131_40_40_15_11 416 26 185 0 0 = (188237, 2605112) := by decide +kernel
private theorem projectionUG131_40_40_15_11_1 : pluckerChunk 131 40 40 15 171 11 20 cML_projectionUG131_40_40_15_11 rIL_projectionUG131_40_40_15_11 416 26 159 188237 2605112 = (1053023, 18941557) := by decide +kernel
private theorem projectionUG131_40_40_15_11_2 : pluckerChunk 131 40 40 15 171 11 20 cML_projectionUG131_40_40_15_11 rIL_projectionUG131_40_40_15_11 416 26 133 1053023 18941557 = (1828078, 49794134) := by decide +kernel
private theorem projectionUG131_40_40_15_11_3 : pluckerChunk 131 40 40 15 171 11 20 cML_projectionUG131_40_40_15_11 rIL_projectionUG131_40_40_15_11 416 26 107 1828078 49794134 = (2321922, 82141696) := by decide +kernel
private theorem projectionUG131_40_40_15_11_4 : pluckerChunk 131 40 40 15 171 11 20 cML_projectionUG131_40_40_15_11 rIL_projectionUG131_40_40_15_11 416 26 81 2321922 82141696 = (2535175, 101421983) := by decide +kernel
private theorem projectionUG131_40_40_15_11_5 : pluckerChunk 131 40 40 15 171 11 20 cML_projectionUG131_40_40_15_11 rIL_projectionUG131_40_40_15_11 416 26 55 2535175 101421983 = (2552363, 103355761) := by decide +kernel
private theorem projectionUG131_40_40_15_11_6 : pluckerChunk 131 40 40 15 171 11 20 cML_projectionUG131_40_40_15_11 rIL_projectionUG131_40_40_15_11 416 26 29 2552363 103355761 = (2552363, 103355761) := by decide +kernel
private theorem projectionUG131_40_40_15_11_7 : pluckerChunk 131 40 40 15 171 11 20 cML_projectionUG131_40_40_15_11 rIL_projectionUG131_40_40_15_11 416 26 3 2552363 103355761 = (2552363, 103355761) := by decide +kernel
private theorem projectionUG131_40_40_15_11_8 : pluckerChunk 131 40 40 15 171 11 20 cML_projectionUG131_40_40_15_11 rIL_projectionUG131_40_40_15_11 416 3 0 2552363 103355761 = (2552363, 103355761) := by decide +kernel
theorem projectionUG131_40_40_15_11 : pluckerUGFast 131 40 40 15 171 11 = (2552363, 103355761) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG131_40_40_15_11 root_projectionUG131_40_40_15_11 cm_projectionUG131_40_40_15_11 rl_projectionUG131_40_40_15_11
  rw [show 40 + 171 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, projectionUG131_40_40_15_11_0]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, projectionUG131_40_40_15_11_1]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, projectionUG131_40_40_15_11_2]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, projectionUG131_40_40_15_11_3]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, projectionUG131_40_40_15_11_4]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, projectionUG131_40_40_15_11_5]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, projectionUG131_40_40_15_11_6]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, projectionUG131_40_40_15_11_7]
  exact projectionUG131_40_40_15_11_8
private def cML_projectionUG131_40_40_15_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 311, 325, 338, 350, 361, 371, 380, 388, 395, 401, 406, 410, 413, 415]
private def rIL_projectionUG131_40_40_15_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396]
private theorem cMF_projectionUG131_40_40_15_15 : cFastB 40 40 15 171 40 40 = 416 := by decide +kernel
private theorem root_projectionUG131_40_40_15_15 : Nat.sqrt 416 = 20 := by decide +kernel
private theorem cm_projectionUG131_40_40_15_15 : buildCMid 40 40 15 171 (nmin (131 + 1) 40) 0 = cML_projectionUG131_40_40_15_15 := by decide +kernel
private theorem rl_projectionUG131_40_40_15_15 : buildRInf 15 416 200 1 = rIL_projectionUG131_40_40_15_15 := by decide +kernel
private theorem projectionUG131_40_40_15_15_0 : pluckerChunk 131 40 40 15 171 15 20 cML_projectionUG131_40_40_15_15 rIL_projectionUG131_40_40_15_15 416 26 185 0 0 = (181321, 3234860) := by decide +kernel
private theorem projectionUG131_40_40_15_15_1 : pluckerChunk 131 40 40 15 171 15 20 cML_projectionUG131_40_40_15_15 rIL_projectionUG131_40_40_15_15 416 26 159 181321 3234860 = (1007465, 22318878) := by decide +kernel
private theorem projectionUG131_40_40_15_15_2 : pluckerChunk 131 40 40 15 171 15 20 cML_projectionUG131_40_40_15_15 rIL_projectionUG131_40_40_15_15 416 26 133 1007465 22318878 = (1731565, 54566730) := by decide +kernel
private theorem projectionUG131_40_40_15_15_3 : pluckerChunk 131 40 40 15 171 15 20 cML_projectionUG131_40_40_15_15 rIL_projectionUG131_40_40_15_15 416 26 107 1731565 54566730 = (2174449, 85659974) := by decide +kernel
private theorem projectionUG131_40_40_15_15_4 : pluckerChunk 131 40 40 15 171 15 20 cML_projectionUG131_40_40_15_15 rIL_projectionUG131_40_40_15_15 416 26 81 2174449 85659974 = (2338518, 101217536) := by decide +kernel
private theorem projectionUG131_40_40_15_15_5 : pluckerChunk 131 40 40 15 171 15 20 cML_projectionUG131_40_40_15_15 rIL_projectionUG131_40_40_15_15 416 26 55 2338518 101217536 = (2343943, 101854825) := by decide +kernel
private theorem projectionUG131_40_40_15_15_6 : pluckerChunk 131 40 40 15 171 15 20 cML_projectionUG131_40_40_15_15 rIL_projectionUG131_40_40_15_15 416 26 29 2343943 101854825 = (2343943, 101854825) := by decide +kernel
private theorem projectionUG131_40_40_15_15_7 : pluckerChunk 131 40 40 15 171 15 20 cML_projectionUG131_40_40_15_15 rIL_projectionUG131_40_40_15_15 416 26 3 2343943 101854825 = (2343943, 101854825) := by decide +kernel
private theorem projectionUG131_40_40_15_15_8 : pluckerChunk 131 40 40 15 171 15 20 cML_projectionUG131_40_40_15_15 rIL_projectionUG131_40_40_15_15 416 3 0 2343943 101854825 = (2343943, 101854825) := by decide +kernel
theorem projectionUG131_40_40_15_15 : pluckerUGFast 131 40 40 15 171 15 = (2343943, 101854825) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG131_40_40_15_15 root_projectionUG131_40_40_15_15 cm_projectionUG131_40_40_15_15 rl_projectionUG131_40_40_15_15
  rw [show 40 + 171 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, projectionUG131_40_40_15_15_0]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, projectionUG131_40_40_15_15_1]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, projectionUG131_40_40_15_15_2]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, projectionUG131_40_40_15_15_3]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, projectionUG131_40_40_15_15_4]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, projectionUG131_40_40_15_15_5]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, projectionUG131_40_40_15_15_6]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, projectionUG131_40_40_15_15_7]
  exact projectionUG131_40_40_15_15_8
theorem projectionStats134_40_40_17 : triStatsFast 134 40 40 17 = (49680, 3809196, 1272117) := by decide +kernel

private theorem projectionRank98_134_40_40_17_0 : triRankChunk 98 40 40 17 70 65 0 = 321467 := by decide +kernel
private theorem projectionRank98_134_40_40_17_1 : triRankChunk 98 40 40 17 65 0 321467 = 1426337 := by decide +kernel
theorem projectionRank98_134_40_40_17 : triRankFastB 98 134 40 40 17 = 1426337 := by
  apply triRankFastB_of_chunk
  rw [show 134 + 1 = 70 + 65 by decide, triRankChunk_add, Nat.zero_add, projectionRank98_134_40_40_17_0]
  exact projectionRank98_134_40_40_17_1
private def cML_projectionUG134_40_40_17_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_projectionUG134_40_40_17_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411]
private theorem cMF_projectionUG134_40_40_17_2 : cFastB 40 40 17 174 40 40 = 432 := by decide +kernel
private theorem root_projectionUG134_40_40_17_2 : Nat.sqrt 432 = 20 := by decide +kernel
private theorem cm_projectionUG134_40_40_17_2 : buildCMid 40 40 17 174 (nmin (134 + 1) 40) 0 = cML_projectionUG134_40_40_17_2 := by decide +kernel
private theorem rl_projectionUG134_40_40_17_2 : buildRInf 2 432 200 1 = rIL_projectionUG134_40_40_17_2 := by decide +kernel
private theorem projectionUG134_40_40_17_2_0 : pluckerChunk 134 40 40 17 174 2 20 cML_projectionUG134_40_40_17_2 rIL_projectionUG134_40_40_17_2 432 26 188 0 0 = (208985, 1010855) := by decide +kernel
private theorem projectionUG134_40_40_17_2_1 : pluckerChunk 134 40 40 17 174 2 20 cML_projectionUG134_40_40_17_2 rIL_projectionUG134_40_40_17_2 432 26 162 208985 1010855 = (1222371, 9750402) := by decide +kernel
private theorem projectionUG134_40_40_17_2_2 : pluckerChunk 134 40 40 17 174 2 20 cML_projectionUG134_40_40_17_2 rIL_projectionUG134_40_40_17_2 432 26 136 1222371 9750402 = (2232408, 34523199) := by decide +kernel
private theorem projectionUG134_40_40_17_2_3 : pluckerChunk 134 40 40 17 174 2 20 cML_projectionUG134_40_40_17_2 rIL_projectionUG134_40_40_17_2 432 26 110 2232408 34523199 = (2956924, 70403771) := by decide +kernel
private theorem projectionUG134_40_40_17_2_4 : pluckerChunk 134 40 40 17 174 2 20 cML_projectionUG134_40_40_17_2 rIL_projectionUG134_40_40_17_2 432 26 84 2956924 70403771 = (3389408, 102782663) := by decide +kernel
private theorem projectionUG134_40_40_17_2_5 : pluckerChunk 134 40 40 17 174 2 20 cML_projectionUG134_40_40_17_2 rIL_projectionUG134_40_40_17_2 432 26 58 3389408 102782663 = (3541741, 117806878) := by decide +kernel
private theorem projectionUG134_40_40_17_2_6 : pluckerChunk 134 40 40 17 174 2 20 cML_projectionUG134_40_40_17_2 rIL_projectionUG134_40_40_17_2 432 26 32 3541741 117806878 = (3548804, 118651572) := by decide +kernel
private theorem projectionUG134_40_40_17_2_7 : pluckerChunk 134 40 40 17 174 2 20 cML_projectionUG134_40_40_17_2 rIL_projectionUG134_40_40_17_2 432 26 6 3548804 118651572 = (3548804, 118651572) := by decide +kernel
private theorem projectionUG134_40_40_17_2_8 : pluckerChunk 134 40 40 17 174 2 20 cML_projectionUG134_40_40_17_2 rIL_projectionUG134_40_40_17_2 432 6 0 3548804 118651572 = (3548804, 118651572) := by decide +kernel
theorem projectionUG134_40_40_17_2 : pluckerUGFast 134 40 40 17 174 2 = (3548804, 118651572) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG134_40_40_17_2 root_projectionUG134_40_40_17_2 cm_projectionUG134_40_40_17_2 rl_projectionUG134_40_40_17_2
  rw [show 40 + 174 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_17_2_0]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_17_2_1]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_17_2_2]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_17_2_3]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_17_2_4]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_17_2_5]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_17_2_6]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_17_2_7]
  exact projectionUG134_40_40_17_2_8
private def cML_projectionUG134_40_40_17_34 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_projectionUG134_40_40_17_34 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397]
private theorem cMF_projectionUG134_40_40_17_34 : cFastB 40 40 17 174 40 40 = 432 := by decide +kernel
private theorem root_projectionUG134_40_40_17_34 : Nat.sqrt 432 = 20 := by decide +kernel
private theorem cm_projectionUG134_40_40_17_34 : buildCMid 40 40 17 174 (nmin (134 + 1) 40) 0 = cML_projectionUG134_40_40_17_34 := by decide +kernel
private theorem rl_projectionUG134_40_40_17_34 : buildRInf 34 432 200 1 = rIL_projectionUG134_40_40_17_34 := by decide +kernel
private theorem projectionUG134_40_40_17_34_0 : pluckerChunk 134 40 40 17 174 34 20 cML_projectionUG134_40_40_17_34 rIL_projectionUG134_40_40_17_34 432 26 188 0 0 = (153657, 5661543) := by decide +kernel
private theorem projectionUG134_40_40_17_34_1 : pluckerChunk 134 40 40 17 174 34 20 cML_projectionUG134_40_40_17_34 rIL_projectionUG134_40_40_17_34 432 26 162 153657 5661543 = (852433, 35012959) := by decide +kernel
private theorem projectionUG134_40_40_17_34_2 : pluckerChunk 134 40 40 17 174 34 20 cML_projectionUG134_40_40_17_34 rIL_projectionUG134_40_40_17_34 432 26 136 852433 35012959 = (1425109, 71279371) := by decide +kernel
private theorem projectionUG134_40_40_17_34_3 : pluckerChunk 134 40 40 17 174 34 20 cML_projectionUG134_40_40_17_34 rIL_projectionUG134_40_40_17_34 432 26 110 1425109 71279371 = (1705769, 96149609) := by decide +kernel
private theorem projectionUG134_40_40_17_34_4 : pluckerChunk 134 40 40 17 174 34 20 cML_projectionUG134_40_40_17_34 rIL_projectionUG134_40_40_17_34 432 26 84 1705769 96149609 = (1743649, 100354379) := by decide +kernel
private theorem projectionUG134_40_40_17_34_5 : pluckerChunk 134 40 40 17 174 34 20 cML_projectionUG134_40_40_17_34 rIL_projectionUG134_40_40_17_34 432 26 58 1743649 100354379 = (1743649, 100354379) := by decide +kernel
private theorem projectionUG134_40_40_17_34_6 : pluckerChunk 134 40 40 17 174 34 20 cML_projectionUG134_40_40_17_34 rIL_projectionUG134_40_40_17_34 432 26 32 1743649 100354379 = (1743649, 100354379) := by decide +kernel
private theorem projectionUG134_40_40_17_34_7 : pluckerChunk 134 40 40 17 174 34 20 cML_projectionUG134_40_40_17_34 rIL_projectionUG134_40_40_17_34 432 26 6 1743649 100354379 = (1743649, 100354379) := by decide +kernel
private theorem projectionUG134_40_40_17_34_8 : pluckerChunk 134 40 40 17 174 34 20 cML_projectionUG134_40_40_17_34 rIL_projectionUG134_40_40_17_34 432 6 0 1743649 100354379 = (1743649, 100354379) := by decide +kernel
theorem projectionUG134_40_40_17_34 : pluckerUGFast 134 40 40 17 174 34 = (1743649, 100354379) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG134_40_40_17_34 root_projectionUG134_40_40_17_34 cm_projectionUG134_40_40_17_34 rl_projectionUG134_40_40_17_34
  rw [show 40 + 174 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_17_34_0]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_17_34_1]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_17_34_2]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_17_34_3]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_17_34_4]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_17_34_5]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_17_34_6]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_17_34_7]
  exact projectionUG134_40_40_17_34_8
theorem projectionStats134_40_40_18 : triStatsFast 134 40 40 18 = (50255, 3853466, 1293957) := by decide +kernel

private theorem projectionRank98_134_40_40_18_0 : triRankChunk 98 40 40 18 70 65 0 = 325147 := by decide +kernel
private theorem projectionRank98_134_40_40_18_1 : triRankChunk 98 40 40 18 65 0 325147 = 1442622 := by decide +kernel
theorem projectionRank98_134_40_40_18 : triRankFastB 98 134 40 40 18 = 1442622 := by
  apply triRankFastB_of_chunk
  rw [show 134 + 1 = 70 + 65 by decide, triRankChunk_add, Nat.zero_add, projectionRank98_134_40_40_18_0]
  exact projectionRank98_134_40_40_18_1
private def cML_projectionUG134_40_40_18_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 284, 301, 317, 332, 346, 359, 371, 382, 392, 401, 409, 416, 422, 427, 431, 434, 436]
private def rIL_projectionUG134_40_40_18_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423]
private theorem cMF_projectionUG134_40_40_18_3 : cFastB 40 40 18 174 40 40 = 437 := by decide +kernel
private theorem root_projectionUG134_40_40_18_3 : Nat.sqrt 437 = 20 := by decide +kernel
private theorem cm_projectionUG134_40_40_18_3 : buildCMid 40 40 18 174 (nmin (134 + 1) 40) 0 = cML_projectionUG134_40_40_18_3 := by decide +kernel
private theorem rl_projectionUG134_40_40_18_3 : buildRInf 3 437 200 1 = rIL_projectionUG134_40_40_18_3 := by decide +kernel
private theorem projectionUG134_40_40_18_3_0 : pluckerChunk 134 40 40 18 174 3 20 cML_projectionUG134_40_40_18_3 rIL_projectionUG134_40_40_18_3 437 26 188 0 0 = (207256, 1209788) := by decide +kernel
private theorem projectionUG134_40_40_18_3_1 : pluckerChunk 134 40 40 18 174 3 20 cML_projectionUG134_40_40_18_3 rIL_projectionUG134_40_40_18_3 437 26 162 207256 1209788 = (1217678, 11023041) := by decide +kernel
private theorem projectionUG134_40_40_18_3_2 : pluckerChunk 134 40 40 18 174 3 20 cML_projectionUG134_40_40_18_3 rIL_projectionUG134_40_40_18_3 437 26 136 1217678 11023041 = (2217446, 37442785) := by decide +kernel
private theorem projectionUG134_40_40_18_3_3 : pluckerChunk 134 40 40 18 174 3 20 cML_projectionUG134_40_40_18_3 rIL_projectionUG134_40_40_18_3 437 26 110 2217446 37442785 = (2926271, 74045871) := by decide +kernel
private theorem projectionUG134_40_40_18_3_4 : pluckerChunk 134 40 40 18 174 3 20 cML_projectionUG134_40_40_18_3 rIL_projectionUG134_40_40_18_3 437 26 84 2926271 74045871 = (3339684, 105854765) := by decide +kernel
private theorem projectionUG134_40_40_18_3_5 : pluckerChunk 134 40 40 18 174 3 20 cML_projectionUG134_40_40_18_3 rIL_projectionUG134_40_40_18_3 437 26 58 3339684 105854765 = (3473244, 119276332) := by decide +kernel
private theorem projectionUG134_40_40_18_3_6 : pluckerChunk 134 40 40 18 174 3 20 cML_projectionUG134_40_40_18_3 rIL_projectionUG134_40_40_18_3 437 26 32 3473244 119276332 = (3477279, 119767269) := by decide +kernel
private theorem projectionUG134_40_40_18_3_7 : pluckerChunk 134 40 40 18 174 3 20 cML_projectionUG134_40_40_18_3 rIL_projectionUG134_40_40_18_3 437 26 6 3477279 119767269 = (3477279, 119767269) := by decide +kernel
private theorem projectionUG134_40_40_18_3_8 : pluckerChunk 134 40 40 18 174 3 20 cML_projectionUG134_40_40_18_3 rIL_projectionUG134_40_40_18_3 437 6 0 3477279 119767269 = (3477279, 119767269) := by decide +kernel
theorem projectionUG134_40_40_18_3 : pluckerUGFast 134 40 40 18 174 3 = (3477279, 119767269) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG134_40_40_18_3 root_projectionUG134_40_40_18_3 cm_projectionUG134_40_40_18_3 rl_projectionUG134_40_40_18_3
  rw [show 40 + 174 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_18_3_0]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_18_3_1]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_18_3_2]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_18_3_3]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_18_3_4]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_18_3_5]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_18_3_6]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_18_3_7]
  exact projectionUG134_40_40_18_3_8
private def cML_projectionUG134_40_40_18_34 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 284, 301, 317, 332, 346, 359, 371, 382, 392, 401, 409, 416, 422, 427, 431, 434, 436]
private def rIL_projectionUG134_40_40_18_34 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432]
private theorem cMF_projectionUG134_40_40_18_34 : cFastB 40 40 18 174 40 40 = 437 := by decide +kernel
private theorem root_projectionUG134_40_40_18_34 : Nat.sqrt 437 = 20 := by decide +kernel
private theorem cm_projectionUG134_40_40_18_34 : buildCMid 40 40 18 174 (nmin (134 + 1) 40) 0 = cML_projectionUG134_40_40_18_34 := by decide +kernel
private theorem rl_projectionUG134_40_40_18_34 : buildRInf 34 437 200 1 = rIL_projectionUG134_40_40_18_34 := by decide +kernel
private theorem projectionUG134_40_40_18_34_0 : pluckerChunk 134 40 40 18 174 34 20 cML_projectionUG134_40_40_18_34 rIL_projectionUG134_40_40_18_34 437 26 188 0 0 = (153657, 5661543) := by decide +kernel
private theorem projectionUG134_40_40_18_34_1 : pluckerChunk 134 40 40 18 174 34 20 cML_projectionUG134_40_40_18_34 rIL_projectionUG134_40_40_18_34 437 26 162 153657 5661543 = (858029, 35211405) := by decide +kernel
private theorem projectionUG134_40_40_18_34_2 : pluckerChunk 134 40 40 18 174 34 20 cML_projectionUG134_40_40_18_34 rIL_projectionUG134_40_40_18_34 437 26 136 858029 35211405 = (1438440, 71904607) := by decide +kernel
private theorem projectionUG134_40_40_18_34_3 : pluckerChunk 134 40 40 18 174 34 20 cML_projectionUG134_40_40_18_34 rIL_projectionUG134_40_40_18_34 437 26 110 1438440 71904607 = (1723455, 97127275) := by decide +kernel
private theorem projectionUG134_40_40_18_34_4 : pluckerChunk 134 40 40 18 174 34 20 cML_projectionUG134_40_40_18_34 rIL_projectionUG134_40_40_18_34 437 26 84 1723455 97127275 = (1762385, 101443066) := by decide +kernel
private theorem projectionUG134_40_40_18_34_5 : pluckerChunk 134 40 40 18 174 34 20 cML_projectionUG134_40_40_18_34 rIL_projectionUG134_40_40_18_34 437 26 58 1762385 101443066 = (1762385, 101443066) := by decide +kernel
private theorem projectionUG134_40_40_18_34_6 : pluckerChunk 134 40 40 18 174 34 20 cML_projectionUG134_40_40_18_34 rIL_projectionUG134_40_40_18_34 437 26 32 1762385 101443066 = (1762385, 101443066) := by decide +kernel
private theorem projectionUG134_40_40_18_34_7 : pluckerChunk 134 40 40 18 174 34 20 cML_projectionUG134_40_40_18_34 rIL_projectionUG134_40_40_18_34 437 26 6 1762385 101443066 = (1762385, 101443066) := by decide +kernel
private theorem projectionUG134_40_40_18_34_8 : pluckerChunk 134 40 40 18 174 34 20 cML_projectionUG134_40_40_18_34 rIL_projectionUG134_40_40_18_34 437 6 0 1762385 101443066 = (1762385, 101443066) := by decide +kernel
theorem projectionUG134_40_40_18_34 : pluckerUGFast 134 40 40 18 174 34 = (1762385, 101443066) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG134_40_40_18_34 root_projectionUG134_40_40_18_34 cm_projectionUG134_40_40_18_34 rl_projectionUG134_40_40_18_34
  rw [show 40 + 174 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_18_34_0]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_18_34_1]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_18_34_2]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_18_34_3]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_18_34_4]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_18_34_5]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_18_34_6]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, projectionUG134_40_40_18_34_7]
  exact projectionUG134_40_40_18_34_8

end Koala7000.MiddleBanks
