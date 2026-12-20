import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet12 : Device := ⟨⟨112, 154, 43, 43, 14, 28, 315⟩, 8500000, 14⟩

private def cML_z12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 300, 315, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_z12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441]
private theorem hMF_z12 : cFastB 43 43 14 197 43 43 = 450 := by decide +kernel
private theorem hsB_z12 : Nat.sqrt 450 = 21 := by decide +kernel
private theorem hML_z12 : buildCMid 43 43 14 197 (nmin (154 + 1) 43) 0 = cML_z12 := by decide +kernel
private theorem hRL_z12 : buildRInf 14 450 200 1 = rIL_z12 := by decide +kernel
private theorem hPK_z12_0 : pluckerChunk 154 43 43 14 197 14 21 cML_z12 rIL_z12 450 40 200 0 0 = (712815, 12971831) := by decide +kernel
private theorem hPK_z12_1 : pluckerChunk 154 43 43 14 197 14 21 cML_z12 rIL_z12 450 40 160 712815 12971831 = (2442706, 75157252) := by decide +kernel
private theorem hPK_z12_2 : pluckerChunk 154 43 43 14 197 14 21 cML_z12 rIL_z12 450 40 120 2442706 75157252 = (3464986, 151661992) := by decide +kernel
private theorem hPK_z12_3 : pluckerChunk 154 43 43 14 197 14 21 cML_z12 rIL_z12 450 40 80 3464986 151661992 = (3777231, 186291147) := by decide +kernel
private theorem hPK_z12_4 : pluckerChunk 154 43 43 14 197 14 21 cML_z12 rIL_z12 450 40 40 3777231 186291147 = (3778354, 186454352) := by decide +kernel
private theorem hPK_z12_5 : pluckerChunk 154 43 43 14 197 14 21 cML_z12 rIL_z12 450 40 0 3778354 186454352 = (3778354, 186454352) := by decide +kernel
private theorem hPK_z12 : pluckerUGFast 154 43 43 14 197 14 = (3778354, 186454352) := by
  apply pluckerUGFast_of_chunk hMF_z12 hsB_z12 hML_z12 hRL_z12
  rw [show 43 + 197 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_z12_0]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_z12_1]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_z12_2]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_z12_3]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_z12_4]
  exact hPK_z12_5
private def cML_v12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 300, 315, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_v12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432]
private theorem hMF_v12 : cFastB 43 43 14 197 43 43 = 450 := by decide +kernel
private theorem hsB_v12 : Nat.sqrt 450 = 21 := by decide +kernel
private theorem hML_v12 : buildCMid 43 43 14 197 (nmin (154 + 1) 43) 0 = cML_v12 := by decide +kernel
private theorem hRL_v12 : buildRInf 28 450 200 1 = rIL_v12 := by decide +kernel
private theorem hTS_v12 : triStatsFast 154 43 43 14 = (60075, 5250525, 1595265) := by decide +kernel
private theorem hTR_v12_0 : triRankChunk 112 43 43 14 80 75 0 = 413136 := by decide +kernel
private theorem hTR_v12_1 : triRankChunk 112 43 43 14 75 0 413136 = 1981050 := by decide +kernel
private theorem hTR_v12 : triRankFastB 112 154 43 43 14 = 1981050 := by
  apply triRankFastB_of_chunk
  rw [show 154 + 1 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_v12_0]
  exact hTR_v12_1
private theorem hPK_v12_0 : pluckerChunk 154 43 43 14 197 28 21 cML_v12 rIL_v12 450 40 200 0 0 = (631265, 20329881) := by decide +kernel
private theorem hPK_v12_1 : pluckerChunk 154 43 43 14 197 28 21 cML_v12 rIL_v12 450 40 160 631265 20329881 = (2103401, 94169438) := by decide +kernel
private theorem hPK_v12_2 : pluckerChunk 154 43 43 14 197 28 21 cML_v12 rIL_v12 450 40 120 2103401 94169438 = (2865281, 161772578) := by decide +kernel
private theorem hPK_v12_3 : pluckerChunk 154 43 43 14 197 28 21 cML_v12 rIL_v12 450 40 80 2865281 161772578 = (2984927, 176351421) := by decide +kernel
private theorem hPK_v12_4 : pluckerChunk 154 43 43 14 197 28 21 cML_v12 rIL_v12 450 40 40 2984927 176351421 = (2984927, 176351421) := by decide +kernel
private theorem hPK_v12_5 : pluckerChunk 154 43 43 14 197 28 21 cML_v12 rIL_v12 450 40 0 2984927 176351421 = (2984927, 176351421) := by decide +kernel
private theorem hPK_v12 : pluckerUGFast 154 43 43 14 197 28 = (2984927, 176351421) := by
  apply pluckerUGFast_of_chunk hMF_v12 hsB_v12 hML_v12 hRL_v12
  rw [show 43 + 197 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_v12_0]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_v12_1]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_v12_2]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_v12_3]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_v12_4]
  exact hPK_v12_5

theorem entry12_3201 : proved 3201 3429 sheet12 := by
  change skewCheck 3201 3429 8500000 14 ⟨112, 154, 43, 43, 14, 28, 315⟩ = true
  exact skewCheck_of_vals hTS_v12 hTR_v12 hPK_z12 hPK_v12 (by decide +kernel)

def sheet40 : Device := ⟨⟨79, 108, 32, 32, 13, 22, 178⟩, 319, 0⟩

private def cML_z40 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_z40 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272]
private theorem hMF_z40 : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem hsB_z40 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_z40 : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_z40 := by decide +kernel
private theorem hRL_z40 : buildRInf 0 280 200 1 = rIL_z40 := by decide +kernel
private theorem hPK_z40_0 : pluckerChunk 108 32 32 13 140 0 16 cML_z40 rIL_z40 280 40 132 0 0 = (488236, 2168459) := by decide +kernel
private theorem hPK_z40_1 : pluckerChunk 108 32 32 13 140 0 16 cML_z40 rIL_z40 280 40 92 488236 2168459 = (1257053, 19583296) := by decide +kernel
private theorem hPK_z40_2 : pluckerChunk 108 32 32 13 140 0 16 cML_z40 rIL_z40 280 40 52 1257053 19583296 = (1586114, 38982190) := by decide +kernel
private theorem hPK_z40_3 : pluckerChunk 108 32 32 13 140 0 16 cML_z40 rIL_z40 280 40 12 1586114 38982190 = (1606389, 40780221) := by decide +kernel
private theorem hPK_z40_4 : pluckerChunk 108 32 32 13 140 0 16 cML_z40 rIL_z40 280 12 0 1606389 40780221 = (1606389, 40780221) := by decide +kernel
private theorem hPK_z40 : pluckerUGFast 108 32 32 13 140 0 = (1606389, 40780221) := by
  apply pluckerUGFast_of_chunk hMF_z40 hsB_z40 hML_z40 hRL_z40
  rw [show 32 + 140 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_z40_0]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_z40_1]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_z40_2]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_z40_3]
  exact hPK_z40_4
private def cML_v40 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_v40 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem hMF_v40 : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem hsB_v40 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_v40 : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_v40 := by decide +kernel
private theorem hRL_v40 : buildRInf 22 280 200 1 = rIL_v40 := by decide +kernel
private theorem hTS_v40 : triStatsFast 108 32 32 13 = (26040, 1607550, 529725) := by decide +kernel
private theorem hTR_v40_0 : triRankChunk 79 32 32 13 80 29 0 = 390136 := by decide +kernel
private theorem hTR_v40_1 : triRankChunk 79 32 32 13 29 0 390136 = 605041 := by decide +kernel
private theorem hTR_v40 : triRankFastB 79 108 32 32 13 = 605041 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_v40_0]
  exact hTR_v40_1
private theorem hPK_v40_0 : pluckerChunk 108 32 32 13 140 22 16 cML_v40 rIL_v40 280 40 132 0 0 = (365495, 9966374) := by decide +kernel
private theorem hPK_v40_1 : pluckerChunk 108 32 32 13 140 22 16 cML_v40 rIL_v40 280 40 92 365495 9966374 = (800895, 32198774) := by decide +kernel
private theorem hPK_v40_2 : pluckerChunk 108 32 32 13 140 22 16 cML_v40 rIL_v40 280 40 52 800895 32198774 = (853665, 36548981) := by decide +kernel
private theorem hPK_v40_3 : pluckerChunk 108 32 32 13 140 22 16 cML_v40 rIL_v40 280 40 12 853665 36548981 = (853665, 36548981) := by decide +kernel
private theorem hPK_v40_4 : pluckerChunk 108 32 32 13 140 22 16 cML_v40 rIL_v40 280 12 0 853665 36548981 = (853665, 36548981) := by decide +kernel
private theorem hPK_v40 : pluckerUGFast 108 32 32 13 140 22 = (853665, 36548981) := by
  apply pluckerUGFast_of_chunk hMF_v40 hsB_v40 hML_v40 hRL_v40
  rw [show 32 + 140 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_v40_0]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_v40_1]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_v40_2]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_v40_3]
  exact hPK_v40_4

theorem entry40_2031 : proved 2031 2340 sheet40 := by
  change skewCheck 2031 2340 319 0 ⟨79, 108, 32, 32, 13, 22, 178⟩ = true
  exact skewCheck_of_vals hTS_v40 hTR_v40 hPK_z40 hPK_v40 (by decide +kernel)

def sheet68 : Device := ⟨⟨73, 100, 30, 30, 11, 5, 119⟩, 8500000, 11⟩

private def cML_z68 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 185, 195, 204, 212, 219, 225, 230, 234, 237, 239]
private def rIL_z68 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222]
private theorem hMF_z68 : cFastB 30 30 11 130 30 30 = 240 := by decide +kernel
private theorem hsB_z68 : Nat.sqrt 240 = 15 := by decide +kernel
private theorem hML_z68 : buildCMid 30 30 11 130 (nmin (100 + 1) 30) 0 = cML_z68 := by decide +kernel
private theorem hRL_z68 : buildRInf 11 240 200 1 = rIL_z68 := by decide +kernel
private theorem hPK_z68_0 : pluckerChunk 100 30 30 11 130 11 15 cML_z68 rIL_z68 240 40 120 0 0 = (353628, 5953273) := by decide +kernel
private theorem hPK_z68_1 : pluckerChunk 100 30 30 11 130 11 15 cML_z68 rIL_z68 240 40 80 353628 5953273 = (748508, 22511073) := by decide +kernel
private theorem hPK_z68_2 : pluckerChunk 100 30 30 11 130 11 15 cML_z68 rIL_z68 240 40 40 748508 22511073 = (804463, 26628508) := by decide +kernel
private theorem hPK_z68_3 : pluckerChunk 100 30 30 11 130 11 15 cML_z68 rIL_z68 240 40 0 804463 26628508 = (804463, 26628508) := by decide +kernel
private theorem hPK_z68 : pluckerUGFast 100 30 30 11 130 11 = (804463, 26628508) := by
  apply pluckerUGFast_of_chunk hMF_z68 hsB_z68 hML_z68 hRL_z68
  rw [show 30 + 130 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_z68_0]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_z68_1]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_z68_2]
  exact hPK_z68_3
private def cML_v68 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 185, 195, 204, 212, 219, 225, 230, 234, 237, 239]
private def rIL_v68 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem hMF_v68 : cFastB 30 30 11 130 30 30 = 240 := by decide +kernel
private theorem hsB_v68 : Nat.sqrt 240 = 15 := by decide +kernel
private theorem hML_v68 : buildCMid 30 30 11 130 (nmin (100 + 1) 30) 0 = cML_v68 := by decide +kernel
private theorem hRL_v68 : buildRInf 5 240 200 1 = rIL_v68 := by decide +kernel
private theorem hTS_v68 : triStatsFast 100 30 30 11 = (20640, 1181380, 387684) := by decide +kernel
private theorem hTR_v68_0 : triRankChunk 73 30 30 11 80 21 0 = 348150 := by decide +kernel
private theorem hTR_v68_1 : triRankChunk 73 30 30 11 21 0 348150 = 441740 := by decide +kernel
private theorem hTR_v68 : triRankFastB 73 100 30 30 11 = 441740 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_v68_0]
  exact hTR_v68_1
private theorem hPK_v68_0 : pluckerChunk 100 30 30 11 130 5 15 cML_v68 rIL_v68 240 40 120 0 0 = (385604, 4030559) := by decide +kernel
private theorem hPK_v68_1 : pluckerChunk 100 30 30 11 130 5 15 cML_v68 rIL_v68 240 40 80 385604 4030559 = (856168, 20215389) := by decide +kernel
private theorem hPK_v68_2 : pluckerChunk 100 30 30 11 130 5 15 cML_v68 rIL_v68 240 40 40 856168 20215389 = (961248, 27335604) := by decide +kernel
private theorem hPK_v68_3 : pluckerChunk 100 30 30 11 130 5 15 cML_v68 rIL_v68 240 40 0 961248 27335604 = (961248, 27335604) := by decide +kernel
private theorem hPK_v68 : pluckerUGFast 100 30 30 11 130 5 = (961248, 27335604) := by
  apply pluckerUGFast_of_chunk hMF_v68 hsB_v68 hML_v68 hRL_v68
  rw [show 30 + 130 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_v68_0]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_v68_1]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_v68_2]
  exact hPK_v68_3

theorem entry68_2601 : proved 2601 2750 sheet68 := by
  change skewCheck 2601 2750 8500000 11 ⟨73, 100, 30, 30, 11, 5, 119⟩ = true
  exact skewCheck_of_vals hTS_v68 hTR_v68 hPK_z68 hPK_v68 (by decide +kernel)

def sheet96 : Device := ⟨⟨62, 85, 25, 25, 10, 17, 167⟩, 319, 0⟩

private def cML_z96 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_z96 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169]
private theorem hMF_z96 : cFastB 25 25 10 110 25 25 = 176 := by decide +kernel
private theorem hsB_z96 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem hML_z96 : buildCMid 25 25 10 110 (nmin (85 + 1) 25) 0 = cML_z96 := by decide +kernel
private theorem hRL_z96 : buildRInf 0 176 200 1 = rIL_z96 := by decide +kernel
private theorem hPK_z96_0 : pluckerChunk 85 25 25 10 110 0 13 cML_z96 rIL_z96 176 40 95 0 0 = (289144, 1593804) := by decide +kernel
private theorem hPK_z96_1 : pluckerChunk 85 25 25 10 110 0 13 cML_z96 rIL_z96 176 40 55 289144 1593804 = (582492, 9977174) := by decide +kernel
private theorem hPK_z96_2 : pluckerChunk 85 25 25 10 110 0 13 cML_z96 rIL_z96 176 40 15 582492 9977174 = (627386, 12661373) := by decide +kernel
private theorem hPK_z96_3 : pluckerChunk 85 25 25 10 110 0 13 cML_z96 rIL_z96 176 15 0 627386 12661373 = (627386, 12661373) := by decide +kernel
private theorem hPK_z96 : pluckerUGFast 85 25 25 10 110 0 = (627386, 12661373) := by
  apply pluckerUGFast_of_chunk hMF_z96 hsB_z96 hML_z96 hRL_z96
  rw [show 25 + 110 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_z96_0]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_z96_1]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_z96_2]
  exact hPK_z96_3
private def cML_v96 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_v96 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem hMF_v96 : cFastB 25 25 10 110 25 25 = 176 := by decide +kernel
private theorem hsB_v96 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem hML_v96 : buildCMid 25 25 10 110 (nmin (85 + 1) 25) 0 = cML_v96 := by decide +kernel
private theorem hRL_v96 : buildRInf 17 176 200 1 = rIL_v96 := by decide +kernel
private theorem hTS_v96 : triStatsFast 85 25 25 10 = (12936, 627880, 204710) := by decide +kernel
private theorem hTR_v96_0 : triRankChunk 62 25 25 10 80 6 0 = 232775 := by decide +kernel
private theorem hTR_v96_1 : triRankChunk 62 25 25 10 6 0 232775 = 236037 := by decide +kernel
private theorem hTR_v96 : triRankFastB 62 85 25 25 10 = 236037 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_v96_0]
  exact hTR_v96_1
private theorem hPK_v96_0 : pluckerChunk 85 25 25 10 110 17 13 cML_v96 rIL_v96 176 40 95 0 0 = (208939, 5075407) := by decide +kernel
private theorem hPK_v96_1 : pluckerChunk 85 25 25 10 110 17 13 cML_v96 rIL_v96 176 40 55 208939 5075407 = (338395, 11377114) := by decide +kernel
private theorem hPK_v96_2 : pluckerChunk 85 25 25 10 110 17 13 cML_v96 rIL_v96 176 40 15 338395 11377114 = (338523, 11387440) := by decide +kernel
private theorem hPK_v96_3 : pluckerChunk 85 25 25 10 110 17 13 cML_v96 rIL_v96 176 15 0 338523 11387440 = (338523, 11387440) := by decide +kernel
private theorem hPK_v96 : pluckerUGFast 85 25 25 10 110 17 = (338523, 11387440) := by
  apply pluckerUGFast_of_chunk hMF_v96 hsB_v96 hML_v96 hRL_v96
  rw [show 25 + 110 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_v96_0]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_v96_1]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_v96_2]
  exact hPK_v96_3

theorem entry96_2601 : proved 2601 2750 sheet96 := by
  change skewCheck 2601 2750 319 0 ⟨62, 85, 25, 25, 10, 17, 167⟩ = true
  exact skewCheck_of_vals hTS_v96 hTR_v96 hPK_z96 hPK_v96 (by decide +kernel)

def sheet124 : Device := ⟨⟨55, 75, 22, 22, 9, 4, 69⟩, 279, 1⟩

private def cML_z124 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_z124 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem hMF_z124 : cFastB 22 22 9 97 22 22 = 140 := by decide +kernel
private theorem hsB_z124 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem hML_z124 : buildCMid 22 22 9 97 (nmin (75 + 1) 22) 0 = cML_z124 := by decide +kernel
private theorem hRL_z124 : buildRInf 1 140 200 1 = rIL_z124 := by decide +kernel
private theorem hPK_z124_0 : pluckerChunk 75 22 22 9 97 1 11 cML_z124 rIL_z124 140 40 79 0 0 = (208008, 1601778) := by decide +kernel
private theorem hPK_z124_1 : pluckerChunk 75 22 22 9 97 1 11 cML_z124 rIL_z124 140 40 39 208008 1601778 = (360674, 6608785) := by decide +kernel
private theorem hPK_z124_2 : pluckerChunk 75 22 22 9 97 1 11 cML_z124 rIL_z124 140 39 0 360674 6608785 = (366253, 6952122) := by decide +kernel
private theorem hPK_z124 : pluckerUGFast 75 22 22 9 97 1 = (366253, 6952122) := by
  apply pluckerUGFast_of_chunk hMF_z124 hsB_z124 hML_z124 hRL_z124
  rw [show 22 + 97 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_z124_0]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_z124_1]
  exact hPK_z124_2
private def cML_v124 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_v124 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139]
private theorem hMF_v124 : cFastB 22 22 9 97 22 22 = 140 := by decide +kernel
private theorem hsB_v124 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem hML_v124 : buildCMid 22 22 9 97 (nmin (75 + 1) 22) 0 = cML_v124 := by decide +kernel
private theorem hRL_v124 : buildRInf 4 140 200 1 = rIL_v124 := by decide +kernel
private theorem hTS_v124 : triStatsFast 75 22 22 9 = (9100, 389585, 126895) := by decide +kernel
private theorem hTR_v124_0 : triRankChunk 55 22 22 9 76 0 0 = 148659 := by decide +kernel
private theorem hTR_v124 : triRankFastB 55 75 22 22 9 = 148659 := by
  apply triRankFastB_of_chunk
  exact hTR_v124_0
private theorem hPK_v124_0 : pluckerChunk 75 22 22 9 97 4 11 cML_v124 rIL_v124 140 40 79 0 0 = (192889, 2254004) := by decide +kernel
private theorem hPK_v124_1 : pluckerChunk 75 22 22 9 97 4 11 cML_v124 rIL_v124 140 40 39 192889 2254004 = (313804, 6788462) := by decide +kernel
private theorem hPK_v124_2 : pluckerChunk 75 22 22 9 97 4 11 cML_v124 rIL_v124 140 39 0 313804 6788462 = (314852, 6858439) := by decide +kernel
private theorem hPK_v124 : pluckerUGFast 75 22 22 9 97 4 = (314852, 6858439) := by
  apply pluckerUGFast_of_chunk hMF_v124 hsB_v124 hML_v124 hRL_v124
  rw [show 22 + 97 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_v124_0]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_v124_1]
  exact hPK_v124_2

theorem entry124_2601 : proved 2601 2750 sheet124 := by
  change skewCheck 2601 2750 279 1 ⟨55, 75, 22, 22, 9, 4, 69⟩ = true
  exact skewCheck_of_vals hTS_v124 hTR_v124 hPK_z124 hPK_v124 (by decide +kernel)

def sheet152 : Device := ⟨⟨46, 63, 19, 19, 7, 4, 69⟩, 319, 0⟩

private def cML_z152 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_z152 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100]
private theorem hMF_z152 : cFastB 19 19 7 82 19 19 = 104 := by decide +kernel
private theorem hsB_z152 : Nat.sqrt 104 = 10 := by decide +kernel
private theorem hML_z152 : buildCMid 19 19 7 82 (nmin (63 + 1) 19) 0 = cML_z152 := by decide +kernel
private theorem hRL_z152 : buildRInf 0 104 200 1 = rIL_z152 := by decide +kernel
private theorem hPK_z152_0 : pluckerChunk 63 19 19 7 82 0 10 cML_z152 rIL_z152 104 40 61 0 0 = (136921, 988005) := by decide +kernel
private theorem hPK_z152_1 : pluckerChunk 63 19 19 7 82 0 10 cML_z152 rIL_z152 104 40 21 136921 988005 = (204081, 3073499) := by decide +kernel
private theorem hPK_z152_2 : pluckerChunk 63 19 19 7 82 0 10 cML_z152 rIL_z152 104 21 0 204081 3073499 = (204103, 3074839) := by decide +kernel
private theorem hPK_z152 : pluckerUGFast 63 19 19 7 82 0 = (204103, 3074839) := by
  apply pluckerUGFast_of_chunk hMF_z152 hsB_z152 hML_z152 hRL_z152
  rw [show 19 + 82 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_z152_0]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_z152_1]
  exact hPK_z152_2
private def cML_v152 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_v152 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102]
private theorem hMF_v152 : cFastB 19 19 7 82 19 19 = 104 := by decide +kernel
private theorem hsB_v152 : Nat.sqrt 104 = 10 := by decide +kernel
private theorem hML_v152 : buildCMid 19 19 7 82 (nmin (63 + 1) 19) 0 = cML_v152 := by decide +kernel
private theorem hRL_v152 : buildRInf 4 104 200 1 = rIL_v152 := by decide +kernel
private theorem hTS_v152 : triStatsFast 63 19 19 7 = (5668, 204464, 67104) := by decide +kernel
private theorem hTR_v152_0 : triRankChunk 46 19 19 7 64 0 0 = 76935 := by decide +kernel
private theorem hTR_v152 : triRankFastB 46 63 19 19 7 = 76935 := by
  apply triRankFastB_of_chunk
  exact hTR_v152_0
private theorem hPK_v152_0 : pluckerChunk 63 19 19 7 82 4 10 cML_v152 rIL_v152 104 40 61 0 0 = (119395, 1524285) := by decide +kernel
private theorem hPK_v152_1 : pluckerChunk 63 19 19 7 82 4 10 cML_v152 rIL_v152 104 40 21 119395 1524285 = (160076, 3010097) := by decide +kernel
private theorem hPK_v152_2 : pluckerChunk 63 19 19 7 82 4 10 cML_v152 rIL_v152 104 21 0 160076 3010097 = (160076, 3010097) := by decide +kernel
private theorem hPK_v152 : pluckerUGFast 63 19 19 7 82 4 = (160076, 3010097) := by
  apply pluckerUGFast_of_chunk hMF_v152 hsB_v152 hML_v152 hRL_v152
  rw [show 19 + 82 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_v152_0]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_v152_1]
  exact hPK_v152_2

theorem entry152_2751 : proved 2751 2900 sheet152 := by
  change skewCheck 2751 2900 319 0 ⟨46, 63, 19, 19, 7, 4, 69⟩ = true
  exact skewCheck_of_vals hTS_v152 hTR_v152 hPK_z152 hPK_v152 (by decide +kernel)

def sheet180 : Device := ⟨⟨39, 53, 16, 16, 6, 0, 73⟩, 119, 1⟩

private def cML_z180 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_z180 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_z180 : cFastB 16 16 6 69 16 16 = 77 := by decide +kernel
private theorem hsB_z180 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem hML_z180 : buildCMid 16 16 6 69 (nmin (53 + 1) 16) 0 = cML_z180 := by decide +kernel
private theorem hRL_z180 : buildRInf 1 77 200 1 = rIL_z180 := by decide +kernel
private theorem hPK_z180_0 : pluckerChunk 53 16 16 6 69 1 8 cML_z180 rIL_z180 77 40 45 0 0 = (80795, 784319) := by decide +kernel
private theorem hPK_z180_1 : pluckerChunk 53 16 16 6 69 1 8 cML_z180 rIL_z180 77 40 5 80795 784319 = (98848, 1365534) := by decide +kernel
private theorem hPK_z180_2 : pluckerChunk 53 16 16 6 69 1 8 cML_z180 rIL_z180 77 5 0 98848 1365534 = (98848, 1365534) := by decide +kernel
private theorem hPK_z180 : pluckerUGFast 53 16 16 6 69 1 = (98848, 1365534) := by
  apply pluckerUGFast_of_chunk hMF_z180 hsB_z180 hML_z180 hRL_z180
  rw [show 16 + 69 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_z180_0]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_z180_1]
  exact hPK_z180_2
private def cML_v180 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_v180 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem hMF_v180 : cFastB 16 16 6 69 16 16 = 77 := by decide +kernel
private theorem hsB_v180 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem hML_v180 : buildCMid 16 16 6 69 (nmin (53 + 1) 16) 0 = cML_v180 := by decide +kernel
private theorem hRL_v180 : buildRInf 0 77 200 1 = rIL_v180 := by decide +kernel
private theorem hTS_v180 : triStatsFast 53 16 16 6 = (3542, 107492, 35308) := by decide +kernel
private theorem hTR_v180_0 : triRankChunk 39 16 16 6 54 0 0 = 41306 := by decide +kernel
private theorem hTR_v180 : triRankFastB 39 53 16 16 6 = 41306 := by
  apply triRankFastB_of_chunk
  exact hTR_v180_0
private theorem hPK_v180_0 : pluckerChunk 53 16 16 6 69 0 8 cML_v180 rIL_v180 77 40 45 0 0 = (85025, 690402) := by decide +kernel
private theorem hPK_v180_1 : pluckerChunk 53 16 16 6 69 0 8 cML_v180 rIL_v180 77 40 5 85025 690402 = (107360, 1371795) := by decide +kernel
private theorem hPK_v180_2 : pluckerChunk 53 16 16 6 69 0 8 cML_v180 rIL_v180 77 5 0 107360 1371795 = (107360, 1371795) := by decide +kernel
private theorem hPK_v180 : pluckerUGFast 53 16 16 6 69 0 = (107360, 1371795) := by
  apply pluckerUGFast_of_chunk hMF_v180 hsB_v180 hML_v180 hRL_v180
  rw [show 16 + 69 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_v180_0]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_v180_1]
  exact hPK_v180_2

theorem entry180_2751 : proved 2751 2900 sheet180 := by
  change skewCheck 2751 2900 119 1 ⟨39, 53, 16, 16, 6, 0, 73⟩ = true
  exact skewCheck_of_vals hTS_v180 hTR_v180 hPK_z180 hPK_v180 (by decide +kernel)

def sheet208 : Device := ⟨⟨33, 45, 13, 13, 5, 0, 64⟩, 229, 0⟩

private def cML_z208 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_z208 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_z208 : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem hsB_z208 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_z208 : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_z208 := by decide +kernel
private theorem hRL_z208 : buildRInf 0 54 200 1 = rIL_z208 := by decide +kernel
private theorem hPK_z208_0 : pluckerChunk 45 13 13 5 58 0 7 cML_z208 rIL_z208 54 40 31 0 0 = (49146, 437433) := by decide +kernel
private theorem hPK_z208_1 : pluckerChunk 45 13 13 5 58 0 7 cML_z208 rIL_z208 54 31 0 49146 437433 = (54628, 605457) := by decide +kernel
private theorem hPK_z208 : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk hMF_z208 hsB_z208 hML_z208 hRL_z208
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_z208_0]
  exact hPK_z208_1
private def cML_v208 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_v208 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_v208 : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem hsB_v208 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_v208 : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_v208 := by decide +kernel
private theorem hRL_v208 : buildRInf 0 54 200 1 = rIL_v208 := by decide +kernel
private theorem hTS_v208 : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := by decide +kernel
private theorem hTR_v208_0 : triRankChunk 33 13 13 5 46 0 0 = 21180 := by decide +kernel
private theorem hTR_v208 : triRankFastB 33 45 13 13 5 = 21180 := by
  apply triRankFastB_of_chunk
  exact hTR_v208_0
private theorem hPK_v208_0 : pluckerChunk 45 13 13 5 58 0 7 cML_v208 rIL_v208 54 40 31 0 0 = (49146, 437433) := by decide +kernel
private theorem hPK_v208_1 : pluckerChunk 45 13 13 5 58 0 7 cML_v208 rIL_v208 54 31 0 49146 437433 = (54628, 605457) := by decide +kernel
private theorem hPK_v208 : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk hMF_v208 hsB_v208 hML_v208 hRL_v208
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_v208_0]
  exact hPK_v208_1

theorem entry208_2751 : proved 2751 2900 sheet208 := by
  change skewCheck 2751 2900 229 0 ⟨33, 45, 13, 13, 5, 0, 64⟩ = true
  exact skewCheck_of_vals hTS_v208 hTR_v208 hPK_z208 hPK_v208 (by decide +kernel)


end Koala7039.Projection.Cases
