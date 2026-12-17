import ProximityPrize.SubmissionLower.AsymRow7021

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace Koala7000.MiddleBanks

open K1 (I)
open Koala7000.TriNodeRank (triCount triDegreeSum triIndexSum triRank)
open Koala7000.Plucker (pluckerU pluckerG)

def asymSurplus (q : BankRow) (order h : ℕ) : Prop :=
  0 < q.S * T7000 + 2 * h * (q.D + q.w) ∧
  0 < (60000 + 1 : ℤ) * (q.A + 1 : ℤ) *
    ((q.S : ℤ) * T7000 * triCount q.D q.w q.t q.u -
      ((b7000 + h : ℕ) : ℤ) * triDegreeSum q.D q.w q.t q.u +
      triIndexSum q.D q.w q.t q.u - (Fintype.card I : ℤ) * triRank q.S q.D q.w q.t q.u) +
    (q.A + 1 : ℤ) * h * ((60000 + 1 : ℤ) * pluckerU q.D q.w q.t q.u (q.D + q.w) order -
      pluckerG q.D q.w q.t q.u (q.D + q.w) order) +
    (60000 + 1 : ℤ) * h * ((q.A + 1 : ℤ) * pluckerU q.D q.w q.t q.u (q.D + q.w) q.g -
      pluckerG q.D q.w q.t q.u (q.D + q.w) q.g)

-- Row win0.o0: S=114, D=155, w=48, t=48, u=21, g=21, A=125
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 406, 426, 445, 463, 480, 496, 511, 525, 538, 550, 561, 571, 580, 588, 595, 601, 606, 610, 613, 615]
private def rIL_o0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603]
private theorem hMF_o0 : cFastB 48 48 21 203 48 48 = 616 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 616 = 24 := by decide +kernel
private theorem hML_o0 : buildCMid 48 48 21 203 (nmin (155 + 1) 48) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 21 616 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 155 48 48 21 = (81312, 7244930, 2506504) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 114 48 48 21 80 76 0 = 616242 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 114 48 48 21 76 0 616242 = 2715031 := by decide +kernel
private theorem hTR_o0 : triRankFastB 114 155 48 48 21 = 2715031 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 155 48 48 21 203 21 24 cML_o0 rIL_o0 616 40 211 0 0 = (692951, 17344381) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 155 48 48 21 203 21 24 cML_o0 rIL_o0 616 40 171 692951 17344381 = (2896388, 103404613) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 155 48 48 21 203 21 24 cML_o0 rIL_o0 616 40 131 2896388 103404613 = (4207588, 204135933) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 155 48 48 21 203 21 24 cML_o0 rIL_o0 616 40 91 4207588 204135933 = (4561734, 243915082) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 155 48 48 21 203 21 24 cML_o0 rIL_o0 616 40 51 4561734 243915082 = (4561955, 243948141) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 155 48 48 21 203 21 24 cML_o0 rIL_o0 616 40 11 4561955 243948141 = (4561955, 243948141) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 155 48 48 21 203 21 24 cML_o0 rIL_o0 616 11 0 4561955 243948141 = (4561955, 243948141) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 155 48 48 21 203 21 = (4561955, 243948141) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 48 + 203 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  exact hPK_o0_6

-- Row win0.o1: S=114, D=155, w=48, t=48, u=21, g=20, A=125
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 406, 426, 445, 463, 480, 496, 511, 525, 538, 550, 561, 571, 580, 588, 595, 601, 606, 610, 613, 615]
private def rIL_o1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595]
private theorem hMF_o1 : cFastB 48 48 21 203 48 48 = 616 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 616 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 48 48 21 203 (nmin (155 + 1) 48) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 20 616 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 155 48 48 21 = (81312, 7244930, 2506504) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 114 48 48 21 80 76 0 = 616242 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 114 48 48 21 76 0 616242 = 2715031 := by decide +kernel
private theorem hTR_o1 : triRankFastB 114 155 48 48 21 = 2715031 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 155 48 48 21 203 20 24 cML_o1 rIL_o1 616 40 211 0 0 = (698901, 16794069) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 155 48 48 21 203 20 24 cML_o1 rIL_o1 616 40 171 698901 16794069 = (2927224, 101525988) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 155 48 48 21 203 20 24 cML_o1 rIL_o1 616 40 131 2927224 101525988 = (4264504, 202886268) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 155 48 48 21 203 20 24 cML_o1 rIL_o1 616 40 91 4264504 202886268 = (4640583, 244824143) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 155 48 48 21 203 20 24 cML_o1 rIL_o1 616 40 51 4640583 244824143 = (4641139, 244906346) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 155 48 48 21 203 20 24 cML_o1 rIL_o1 616 40 11 4641139 244906346 = (4641139, 244906346) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 155 48 48 21 203 20 24 cML_o1 rIL_o1 616 11 0 4641139 244906346 = (4641139, 244906346) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 155 48 48 21 203 20 = (4641139, 244906346) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 48 + 203 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6

private theorem oneBudget0 (h : ℕ) (hl : 1101 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨114,155,48,48,21,20,125⟩ 21 h := by
  have ht := (triStatsFast_eq 155 48 48 21).symm.trans hTS_o0
  have hr := (triRankFastB_eq 114 155 48 48 21).symm.trans hTR_o0
  have hp := (pluckerUGFast_eq 155 48 48 21 203 21 (by decide) (by decide +kernel)).symm.trans hPK_o0
  have hq := (pluckerUGFast_eq 155 48 48 21 203 20 (by decide) (by decide +kernel)).symm.trans hPK_o1
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (155 : ℕ) + 48 = 203 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win1.o2: S=126, D=172, w=51, t=51, u=18, g=18, A=144
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 437, 456, 475, 493, 510, 526, 541, 555, 568, 580, 591, 601, 610, 618, 625, 631, 636, 640, 643, 645]
private def rIL_o2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643]
private theorem hMF_o2 : cFastB 51 51 18 223 51 51 = 646 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 646 = 25 := by decide +kernel
private theorem hML_o2 : buildCMid 51 51 18 223 (nmin (172 + 1) 51) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 18 646 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 172 51 51 18 = (95285, 9368615, 3037625) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 126 51 51 18 80 93 0 = 551456 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 126 51 51 18 80 13 551456 = 3473410 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 126 51 51 18 13 0 3473410 = 3526645 := by decide +kernel
private theorem hTR_o2 : triRankFastB 126 172 51 51 18 = 3526645 := by
  apply triRankFastB_of_chunk
  rw [show 172 + 1 = 80 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 93 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 172 51 51 18 223 18 25 cML_o2 rIL_o2 646 40 234 0 0 = (811527, 17874903) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 172 51 51 18 223 18 25 cML_o2 rIL_o2 646 40 194 811527 17874903 = (3580421, 114690298) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 172 51 51 18 223 18 25 cML_o2 rIL_o2 646 40 154 3580421 114690298 = (5491661, 252723478) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 172 51 51 18 223 18 25 cML_o2 rIL_o2 646 40 114 5491661 252723478 = (6369382, 349863709) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 172 51 51 18 223 18 25 cML_o2 rIL_o2 646 40 74 6369382 349863709 = (6449670, 361403207) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 172 51 51 18 223 18 25 cML_o2 rIL_o2 646 40 34 6449670 361403207 = (6449670, 361403207) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 172 51 51 18 223 18 25 cML_o2 rIL_o2 646 34 0 6449670 361403207 = (6449670, 361403207) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 172 51 51 18 223 18 = (6449670, 361403207) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 51 + 223 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6

-- Row win1.o3: S=126, D=172, w=51, t=51, u=18, g=28, A=144
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 437, 456, 475, 493, 510, 526, 541, 555, 568, 580, 591, 601, 610, 618, 625, 631, 636, 640, 643, 645]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631]
private theorem hMF_o3 : cFastB 51 51 18 223 51 51 = 646 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 646 = 25 := by decide +kernel
private theorem hML_o3 : buildCMid 51 51 18 223 (nmin (172 + 1) 51) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 28 646 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 172 51 51 18 = (95285, 9368615, 3037625) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 126 51 51 18 80 93 0 = 551456 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 126 51 51 18 80 13 551456 = 3473410 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 126 51 51 18 13 0 3473410 = 3526645 := by decide +kernel
private theorem hTR_o3 : triRankFastB 126 172 51 51 18 = 3526645 := by
  apply triRankFastB_of_chunk
  rw [show 172 + 1 = 80 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 93 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 172 51 51 18 223 28 25 cML_o3 rIL_o3 646 40 234 0 0 = (752057, 24088453) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 172 51 51 18 223 28 25 cML_o3 rIL_o3 646 40 194 752057 24088453 = (3268488, 137742385) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 172 51 51 18 223 28 25 cML_o3 rIL_o3 646 40 154 3268488 137742385 = (4910928, 273169885) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 172 51 51 18 223 28 25 cML_o3 rIL_o3 646 40 114 4910928 273169885 = (5523864, 346724896) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 172 51 51 18 223 28 25 cML_o3 rIL_o3 646 40 74 5523864 346724896 = (5539299, 349098572) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 172 51 51 18 223 28 25 cML_o3 rIL_o3 646 40 34 5539299 349098572 = (5539299, 349098572) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 172 51 51 18 223 28 25 cML_o3 rIL_o3 646 34 0 5539299 349098572 = (5539299, 349098572) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 172 51 51 18 223 28 = (5539299, 349098572) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 51 + 223 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6

private theorem oneBudget1 (h : ℕ) (hl : 3301 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨126,172,51,51,18,28,144⟩ 18 h := by
  have ht := (triStatsFast_eq 172 51 51 18).symm.trans hTS_o2
  have hr := (triRankFastB_eq 126 172 51 51 18).symm.trans hTR_o2
  have hp := (pluckerUGFast_eq 172 51 51 18 223 18 (by decide) (by decide +kernel)).symm.trans hPK_o2
  have hq := (pluckerUGFast_eq 172 51 51 18 223 28 (by decide) (by decide +kernel)).symm.trans hPK_o3
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (172 : ℕ) + 51 = 223 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win2.o4: S=125, D=171, w=51, t=51, u=19, g=19, A=144
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 470, 489, 507, 524, 540, 555, 569, 582, 594, 605, 615, 624, 632, 639, 645, 650, 654, 657, 659]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655]
private theorem hMF_o4 : cFastB 51 51 19 222 51 51 = 660 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 660 = 25 := by decide +kernel
private theorem hML_o4 : buildCMid 51 51 19 222 (nmin (171 + 1) 51) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 19 660 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 171 51 51 19 = (96690, 9458900, 3107520) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 125 51 51 19 80 92 0 = 562425 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 125 51 51 19 80 12 562425 = 3492452 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 125 51 51 19 12 0 3492452 = 3534949 := by decide +kernel
private theorem hTR_o4 : triRankFastB 125 171 51 51 19 = 3534949 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 171 51 51 19 222 19 25 cML_o4 rIL_o4 660 40 233 0 0 = (800051, 18418881) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 171 51 51 19 222 19 25 cML_o4 rIL_o4 660 40 193 800051 18418881 = (3577512, 117890945) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 171 51 51 19 222 19 25 cML_o4 rIL_o4 660 40 153 3577512 117890945 = (5480712, 256910545) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 171 51 51 19 222 19 25 cML_o4 rIL_o4 660 40 113 5480712 256910545 = (6328168, 351271063) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 171 51 51 19 222 19 25 cML_o4 rIL_o4 660 40 73 6328168 351271063 = (6393887, 360752500) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 171 51 51 19 222 19 25 cML_o4 rIL_o4 660 40 33 6393887 360752500 = (6393887, 360752500) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 171 51 51 19 222 19 25 cML_o4 rIL_o4 660 33 0 6393887 360752500 = (6393887, 360752500) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 171 51 51 19 222 19 = (6393887, 360752500) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 51 + 222 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  exact hPK_o4_6

-- Row win2.o5: S=125, D=171, w=51, t=51, u=19, g=28, A=144
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 470, 489, 507, 524, 540, 555, 569, 582, 594, 605, 615, 624, 632, 639, 645, 650, 654, 657, 659]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631]
private theorem hMF_o5 : cFastB 51 51 19 222 51 51 = 660 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 660 = 25 := by decide +kernel
private theorem hML_o5 : buildCMid 51 51 19 222 (nmin (171 + 1) 51) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 28 660 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 171 51 51 19 = (96690, 9458900, 3107520) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 125 51 51 19 80 92 0 = 562425 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 125 51 51 19 80 12 562425 = 3492452 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 125 51 51 19 12 0 3492452 = 3534949 := by decide +kernel
private theorem hTR_o5 : triRankFastB 125 171 51 51 19 = 3534949 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 171 51 51 19 222 28 25 cML_o5 rIL_o5 660 40 233 0 0 = (746501, 23907189) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 171 51 51 19 222 28 25 cML_o5 rIL_o5 660 40 193 746501 23907189 = (3292850, 138407942) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 171 51 51 19 222 28 25 cML_o5 rIL_o5 660 40 153 3292850 138407942 = (4950050, 274628742) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 171 51 51 19 222 28 25 cML_o5 rIL_o5 660 40 113 4950050 274628742 = (5556470, 347163886) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 171 51 51 19 222 28 25 cML_o5 rIL_o5 660 40 73 5556470 347163886 = (5569895, 349223885) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 171 51 51 19 222 28 25 cML_o5 rIL_o5 660 40 33 5569895 349223885 = (5569895, 349223885) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 171 51 51 19 222 28 25 cML_o5 rIL_o5 660 33 0 5569895 349223885 = (5569895, 349223885) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 171 51 51 19 222 28 = (5569895, 349223885) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 51 + 222 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  exact hPK_o5_6

private theorem oneBudget2 (h : ℕ) (hl : 3376 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨125,171,51,51,19,28,144⟩ 19 h := by
  have ht := (triStatsFast_eq 171 51 51 19).symm.trans hTS_o4
  have hr := (triRankFastB_eq 125 171 51 51 19).symm.trans hTR_o4
  have hp := (pluckerUGFast_eq 171 51 51 19 222 19 (by decide) (by decide +kernel)).symm.trans hPK_o4
  have hq := (pluckerUGFast_eq 171 51 51 19 222 28 (by decide) (by decide +kernel)).symm.trans hPK_o5
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (171 : ℕ) + 51 = 222 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win3.o6: S=125, D=171, w=51, t=51, u=18, g=18, A=144
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 437, 456, 475, 493, 510, 526, 541, 555, 568, 580, 591, 601, 610, 618, 625, 631, 636, 640, 643, 645]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643]
private theorem hMF_o6 : cFastB 51 51 18 222 51 51 = 646 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 646 = 25 := by decide +kernel
private theorem hML_o6 : buildCMid 51 51 18 222 (nmin (171 + 1) 51) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 18 646 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 171 51 51 18 = (94639, 9257503, 3016478) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 125 51 51 18 80 92 0 = 551456 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 125 51 51 18 80 12 551456 = 3419225 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 125 51 51 18 12 0 3419225 = 3461722 := by decide +kernel
private theorem hTR_o6 : triRankFastB 125 171 51 51 18 = 3461722 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 171 51 51 18 222 18 25 cML_o6 rIL_o6 646 40 233 0 0 = (805580, 17744201) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 171 51 51 18 222 18 25 cML_o6 rIL_o6 646 40 193 805580 17744201 = (3549888, 113685544) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 171 51 51 18 222 18 25 cML_o6 rIL_o6 646 40 153 3549888 113685544 = (5435288, 249818564) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 171 51 51 18 222 18 25 cML_o6 rIL_o6 646 40 113 5435288 249818564 = (6287238, 344032916) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 171 51 51 18 222 18 25 cML_o6 rIL_o6 646 40 73 6287238 344032916 = (6358759, 354303716) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 171 51 51 18 222 18 25 cML_o6 rIL_o6 646 40 33 6358759 354303716 = (6358759, 354303716) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 171 51 51 18 222 18 25 cML_o6 rIL_o6 646 33 0 6358759 354303716 = (6358759, 354303716) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 171 51 51 18 222 18 = (6358759, 354303716) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 51 + 222 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  exact hPK_o6_6

-- Row win3.o7: S=125, D=171, w=51, t=51, u=18, g=28, A=144
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 437, 456, 475, 493, 510, 526, 541, 555, 568, 580, 591, 601, 610, 618, 625, 631, 636, 640, 643, 645]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631]
private theorem hMF_o7 : cFastB 51 51 18 222 51 51 = 646 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 646 = 25 := by decide +kernel
private theorem hML_o7 : buildCMid 51 51 18 222 (nmin (171 + 1) 51) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 28 646 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 171 51 51 18 = (94639, 9257503, 3016478) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 125 51 51 18 80 92 0 = 551456 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 125 51 51 18 80 12 551456 = 3419225 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 125 51 51 18 12 0 3419225 = 3461722 := by decide +kernel
private theorem hTR_o7 : triRankFastB 125 171 51 51 18 = 3461722 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 171 51 51 18 222 28 25 cML_o7 rIL_o7 646 40 233 0 0 = (746110, 23898281) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 171 51 51 18 222 28 25 cML_o7 rIL_o7 646 40 193 746110 23898281 = (3237955, 136425698) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 171 51 51 18 222 28 25 cML_o7 rIL_o7 646 40 153 3237955 136425698 = (4854555, 269684238) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 171 51 51 18 222 28 25 cML_o7 rIL_o7 646 40 113 4854555 269684238 = (5442775, 340184595) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 171 51 51 18 222 28 25 cML_o7 rIL_o7 646 40 73 5442775 340184595 = (5455108, 342081928) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 171 51 51 18 222 28 25 cML_o7 rIL_o7 646 40 33 5455108 342081928 = (5455108, 342081928) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 171 51 51 18 222 28 25 cML_o7 rIL_o7 646 33 0 5455108 342081928 = (5455108, 342081928) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 171 51 51 18 222 28 = (5455108, 342081928) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 51 + 222 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  exact hPK_o7_6

private theorem oneBudget3 (h : ℕ) (hl : 3451 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨125,171,51,51,18,28,144⟩ 18 h := by
  have ht := (triStatsFast_eq 171 51 51 18).symm.trans hTS_o6
  have hr := (triRankFastB_eq 125 171 51 51 18).symm.trans hTR_o6
  have hp := (pluckerUGFast_eq 171 51 51 18 222 18 (by decide) (by decide +kernel)).symm.trans hPK_o6
  have hq := (pluckerUGFast_eq 171 51 51 18 222 28 (by decide) (by decide +kernel)).symm.trans hPK_o7
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (171 : ℕ) + 51 = 222 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win4.o8: S=126, D=172, w=51, t=50, u=18, g=18, A=144
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 437, 456, 475, 493, 510, 526, 541, 555, 568, 580, 591, 601, 610, 618, 625, 631, 636, 640, 643]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643]
private theorem hMF_o8 : cFastB 51 50 18 223 50 51 = 645 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 645 = 25 := by decide +kernel
private theorem hML_o8 : buildCMid 51 50 18 223 (nmin (172 + 1) 50) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 18 645 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 172 51 50 18 = (95163, 9355012, 3031403) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 126 51 50 18 80 93 0 = 550168 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 126 51 50 18 80 13 550168 = 3469833 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 126 51 50 18 13 0 3469833 = 3523068 := by decide +kernel
private theorem hTR_o8 : triRankFastB 126 172 51 50 18 = 3523068 := by
  apply triRankFastB_of_chunk
  rw [show 172 + 1 = 80 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 93 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 172 51 50 18 223 18 25 cML_o8 rIL_o8 645 40 234 0 0 = (811527, 17874903) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 172 51 50 18 223 18 25 cML_o8 rIL_o8 645 40 194 811527 17874903 = (3577019, 114657415) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 172 51 50 18 223 18 25 cML_o8 rIL_o8 645 40 154 3577019 114657415 = (5484839, 252542975) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 172 51 50 18 223 18 25 cML_o8 rIL_o8 645 40 114 5484839 252542975 = (6360740, 349521472) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 172 51 50 18 223 18 25 cML_o8 rIL_o8 645 40 74 6360740 349521472 = (6440703, 361016813) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 172 51 50 18 223 18 25 cML_o8 rIL_o8 645 40 34 6440703 361016813 = (6440703, 361016813) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 172 51 50 18 223 18 25 cML_o8 rIL_o8 645 34 0 6440703 361016813 = (6440703, 361016813) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 172 51 50 18 223 18 = (6440703, 361016813) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 51 + 223 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  exact hPK_o8_6

-- Row win4.o9: S=126, D=172, w=51, t=50, u=18, g=28, A=144
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 437, 456, 475, 493, 510, 526, 541, 555, 568, 580, 591, 601, 610, 618, 625, 631, 636, 640, 643]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631]
private theorem hMF_o9 : cFastB 51 50 18 223 50 51 = 645 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 645 = 25 := by decide +kernel
private theorem hML_o9 : buildCMid 51 50 18 223 (nmin (172 + 1) 50) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 28 645 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 172 51 50 18 = (95163, 9355012, 3031403) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 126 51 50 18 80 93 0 = 550168 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 126 51 50 18 80 13 550168 = 3469833 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 126 51 50 18 13 0 3469833 = 3523068 := by decide +kernel
private theorem hTR_o9 : triRankFastB 126 172 51 50 18 = 3523068 := by
  apply triRankFastB_of_chunk
  rw [show 172 + 1 = 80 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 93 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 172 51 50 18 223 28 25 cML_o9 rIL_o9 645 40 234 0 0 = (752057, 24088453) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 172 51 50 18 223 28 25 cML_o9 rIL_o9 645 40 194 752057 24088453 = (3265356, 137682297) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 172 51 50 18 223 28 25 cML_o9 rIL_o9 645 40 154 3265356 137682297 = (4904856, 272947337) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 172 51 50 18 223 28 25 cML_o9 rIL_o9 645 40 114 4904856 272947337 = (5516452, 346365412) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 172 51 50 18 223 28 25 cML_o9 rIL_o9 645 40 74 5516452 346365412 = (5531796, 348725542) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 172 51 50 18 223 28 25 cML_o9 rIL_o9 645 40 34 5531796 348725542 = (5531796, 348725542) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 172 51 50 18 223 28 25 cML_o9 rIL_o9 645 34 0 5531796 348725542 = (5531796, 348725542) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 172 51 50 18 223 28 = (5531796, 348725542) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 51 + 223 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  exact hPK_o9_6

private theorem oneBudget4 (h : ℕ) (hl : 3511 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨126,172,51,50,18,28,144⟩ 18 h := by
  have ht := (triStatsFast_eq 172 51 50 18).symm.trans hTS_o8
  have hr := (triRankFastB_eq 126 172 51 50 18).symm.trans hTR_o8
  have hp := (pluckerUGFast_eq 172 51 50 18 223 18 (by decide) (by decide +kernel)).symm.trans hPK_o8
  have hq := (pluckerUGFast_eq 172 51 50 18 223 28 (by decide) (by decide +kernel)).symm.trans hPK_o9
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (172 : ℕ) + 51 = 223 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win5.o10: S=125, D=171, w=50, t=50, u=18, g=18, A=149
private def cML_o10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 437, 456, 474, 491, 507, 522, 536, 549, 561, 572, 582, 591, 599, 606, 612, 617, 621, 624, 626]
private def rIL_o10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609]
private theorem hMF_o10 : cFastB 50 50 18 221 50 50 = 627 := by decide +kernel
private theorem hsB_o10 : Nat.sqrt 627 = 25 := by decide +kernel
private theorem hML_o10 : buildCMid 50 50 18 221 (nmin (171 + 1) 50) 0 = cML_o10 := by decide +kernel
private theorem hRL_o10 : buildRInf 18 627 200 1 = rIL_o10 := by decide +kernel
private theorem hTS_o10 : triStatsFast 171 50 50 18 = (92169, 8994733, 2890508) := by decide +kernel
private theorem hTR_o10_0 : triRankChunk 125 50 50 18 80 92 0 = 528247 := by decide +kernel
private theorem hTR_o10_1 : triRankChunk 125 50 50 18 80 12 528247 = 3339778 := by decide +kernel
private theorem hTR_o10_2 : triRankChunk 125 50 50 18 12 0 3339778 = 3382275 := by decide +kernel
private theorem hTR_o10 : triRankFastB 125 171 50 50 18 = 3382275 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o10_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_o10_1]
  exact hTR_o10_2
private theorem hPK_o10_0 : pluckerChunk 171 50 50 18 221 18 25 cML_o10 rIL_o10 627 40 231 0 0 = (805580, 17744201) := by decide +kernel
private theorem hPK_o10_1 : pluckerChunk 171 50 50 18 221 18 25 cML_o10 rIL_o10 627 40 191 805580 17744201 = (3485103, 112702663) := by decide +kernel
private theorem hPK_o10_2 : pluckerChunk 171 50 50 18 221 18 25 cML_o10 rIL_o10 627 40 151 3485103 112702663 = (5306923, 245688583) := by decide +kernel
private theorem hPK_o10_3 : pluckerChunk 171 50 50 18 221 18 25 cML_o10 rIL_o10 627 40 111 5306923 245688583 = (6125693, 336838234) := by decide +kernel
private theorem hPK_o10_4 : pluckerChunk 171 50 50 18 221 18 25 cML_o10 rIL_o10 627 40 71 6125693 336838234 = (6191898, 346384138) := by decide +kernel
private theorem hPK_o10_5 : pluckerChunk 171 50 50 18 221 18 25 cML_o10 rIL_o10 627 40 31 6191898 346384138 = (6191898, 346384138) := by decide +kernel
private theorem hPK_o10_6 : pluckerChunk 171 50 50 18 221 18 25 cML_o10 rIL_o10 627 31 0 6191898 346384138 = (6191898, 346384138) := by decide +kernel
private theorem hPK_o10 : pluckerUGFast 171 50 50 18 221 18 = (6191898, 346384138) := by
  apply pluckerUGFast_of_chunk hMF_o10 hsB_o10 hML_o10 hRL_o10
  rw [show 50 + 221 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o10_0]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o10_1]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o10_2]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o10_3]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o10_4]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o10_5]
  exact hPK_o10_6

-- Row win5.o11: S=125, D=171, w=50, t=50, u=18, g=29, A=149
private def cML_o11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 437, 456, 474, 491, 507, 522, 536, 549, 561, 572, 582, 591, 599, 606, 612, 617, 621, 624, 626]
private def rIL_o11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588]
private theorem hMF_o11 : cFastB 50 50 18 221 50 50 = 627 := by decide +kernel
private theorem hsB_o11 : Nat.sqrt 627 = 25 := by decide +kernel
private theorem hML_o11 : buildCMid 50 50 18 221 (nmin (171 + 1) 50) 0 = cML_o11 := by decide +kernel
private theorem hRL_o11 : buildRInf 29 627 200 1 = rIL_o11 := by decide +kernel
private theorem hTS_o11 : triStatsFast 171 50 50 18 = (92169, 8994733, 2890508) := by decide +kernel
private theorem hTR_o11_0 : triRankChunk 125 50 50 18 80 92 0 = 528247 := by decide +kernel
private theorem hTR_o11_1 : triRankChunk 125 50 50 18 80 12 528247 = 3339778 := by decide +kernel
private theorem hTR_o11_2 : triRankChunk 125 50 50 18 12 0 3339778 = 3382275 := by decide +kernel
private theorem hTR_o11 : triRankFastB 125 171 50 50 18 = 3382275 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o11_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_o11_1]
  exact hTR_o11_2
private theorem hPK_o11_0 : pluckerChunk 171 50 50 18 221 29 25 cML_o11 rIL_o11 627 40 231 0 0 = (740163, 24448272) := by decide +kernel
private theorem hPK_o11_1 : pluckerChunk 171 50 50 18 221 29 25 cML_o11 rIL_o11 627 40 191 740163 24448272 = (3149108, 136742967) := by decide +kernel
private theorem hPK_o11_2 : pluckerChunk 171 50 50 18 221 29 25 cML_o11 rIL_o11 627 40 151 3149108 136742967 = (4685688, 266063927) := by decide +kernel
private theorem hPK_o11_3 : pluckerChunk 171 50 50 18 221 29 25 cML_o11 rIL_o11 627 40 111 4685688 266063927 = (5225629, 331584829) := by decide +kernel
private theorem hPK_o11_4 : pluckerChunk 171 50 50 18 221 29 25 cML_o11 rIL_o11 627 40 71 5225629 331584829 = (5234079, 332898755) := by decide +kernel
private theorem hPK_o11_5 : pluckerChunk 171 50 50 18 221 29 25 cML_o11 rIL_o11 627 40 31 5234079 332898755 = (5234079, 332898755) := by decide +kernel
private theorem hPK_o11_6 : pluckerChunk 171 50 50 18 221 29 25 cML_o11 rIL_o11 627 31 0 5234079 332898755 = (5234079, 332898755) := by decide +kernel
private theorem hPK_o11 : pluckerUGFast 171 50 50 18 221 29 = (5234079, 332898755) := by
  apply pluckerUGFast_of_chunk hMF_o11 hsB_o11 hML_o11 hRL_o11
  rw [show 50 + 221 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o11_0]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o11_1]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o11_2]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o11_3]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o11_4]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o11_5]
  exact hPK_o11_6

private theorem oneBudget5 (h : ℕ) (hl : 3550 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨125,171,50,50,18,29,149⟩ 18 h := by
  have ht := (triStatsFast_eq 171 50 50 18).symm.trans hTS_o10
  have hr := (triRankFastB_eq 125 171 50 50 18).symm.trans hTR_o10
  have hp := (pluckerUGFast_eq 171 50 50 18 221 18 (by decide) (by decide +kernel)).symm.trans hPK_o10
  have hq := (pluckerUGFast_eq 171 50 50 18 221 29 (by decide) (by decide +kernel)).symm.trans hPK_o11
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (171 : ℕ) + 50 = 221 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win6.o12: S=125, D=171, w=50, t=50, u=18, g=18, A=144
private def cML_o12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 437, 456, 474, 491, 507, 522, 536, 549, 561, 572, 582, 591, 599, 606, 612, 617, 621, 624, 626]
private def rIL_o12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609]
private theorem hMF_o12 : cFastB 50 50 18 221 50 50 = 627 := by decide +kernel
private theorem hsB_o12 : Nat.sqrt 627 = 25 := by decide +kernel
private theorem hML_o12 : buildCMid 50 50 18 221 (nmin (171 + 1) 50) 0 = cML_o12 := by decide +kernel
private theorem hRL_o12 : buildRInf 18 627 200 1 = rIL_o12 := by decide +kernel
private theorem hTS_o12 : triStatsFast 171 50 50 18 = (92169, 8994733, 2890508) := by decide +kernel
private theorem hTR_o12_0 : triRankChunk 125 50 50 18 80 92 0 = 528247 := by decide +kernel
private theorem hTR_o12_1 : triRankChunk 125 50 50 18 80 12 528247 = 3339778 := by decide +kernel
private theorem hTR_o12_2 : triRankChunk 125 50 50 18 12 0 3339778 = 3382275 := by decide +kernel
private theorem hTR_o12 : triRankFastB 125 171 50 50 18 = 3382275 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o12_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_o12_1]
  exact hTR_o12_2
private theorem hPK_o12_0 : pluckerChunk 171 50 50 18 221 18 25 cML_o12 rIL_o12 627 40 231 0 0 = (805580, 17744201) := by decide +kernel
private theorem hPK_o12_1 : pluckerChunk 171 50 50 18 221 18 25 cML_o12 rIL_o12 627 40 191 805580 17744201 = (3485103, 112702663) := by decide +kernel
private theorem hPK_o12_2 : pluckerChunk 171 50 50 18 221 18 25 cML_o12 rIL_o12 627 40 151 3485103 112702663 = (5306923, 245688583) := by decide +kernel
private theorem hPK_o12_3 : pluckerChunk 171 50 50 18 221 18 25 cML_o12 rIL_o12 627 40 111 5306923 245688583 = (6125693, 336838234) := by decide +kernel
private theorem hPK_o12_4 : pluckerChunk 171 50 50 18 221 18 25 cML_o12 rIL_o12 627 40 71 6125693 336838234 = (6191898, 346384138) := by decide +kernel
private theorem hPK_o12_5 : pluckerChunk 171 50 50 18 221 18 25 cML_o12 rIL_o12 627 40 31 6191898 346384138 = (6191898, 346384138) := by decide +kernel
private theorem hPK_o12_6 : pluckerChunk 171 50 50 18 221 18 25 cML_o12 rIL_o12 627 31 0 6191898 346384138 = (6191898, 346384138) := by decide +kernel
private theorem hPK_o12 : pluckerUGFast 171 50 50 18 221 18 = (6191898, 346384138) := by
  apply pluckerUGFast_of_chunk hMF_o12 hsB_o12 hML_o12 hRL_o12
  rw [show 50 + 221 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o12_0]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o12_1]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o12_2]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o12_3]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o12_4]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o12_5]
  exact hPK_o12_6

-- Row win6.o13: S=125, D=171, w=50, t=50, u=18, g=28, A=144
private def cML_o13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 437, 456, 474, 491, 507, 522, 536, 549, 561, 572, 582, 591, 599, 606, 612, 617, 621, 624, 626]
private def rIL_o13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588]
private theorem hMF_o13 : cFastB 50 50 18 221 50 50 = 627 := by decide +kernel
private theorem hsB_o13 : Nat.sqrt 627 = 25 := by decide +kernel
private theorem hML_o13 : buildCMid 50 50 18 221 (nmin (171 + 1) 50) 0 = cML_o13 := by decide +kernel
private theorem hRL_o13 : buildRInf 28 627 200 1 = rIL_o13 := by decide +kernel
private theorem hTS_o13 : triStatsFast 171 50 50 18 = (92169, 8994733, 2890508) := by decide +kernel
private theorem hTR_o13_0 : triRankChunk 125 50 50 18 80 92 0 = 528247 := by decide +kernel
private theorem hTR_o13_1 : triRankChunk 125 50 50 18 80 12 528247 = 3339778 := by decide +kernel
private theorem hTR_o13_2 : triRankChunk 125 50 50 18 12 0 3339778 = 3382275 := by decide +kernel
private theorem hTR_o13 : triRankFastB 125 171 50 50 18 = 3382275 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o13_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_o13_1]
  exact hTR_o13_2
private theorem hPK_o13_0 : pluckerChunk 171 50 50 18 221 28 25 cML_o13 rIL_o13 627 40 231 0 0 = (746110, 23898281) := by decide +kernel
private theorem hPK_o13_1 : pluckerChunk 171 50 50 18 221 28 25 cML_o13 rIL_o13 627 40 191 746110 23898281 = (3179090, 134897781) := by decide +kernel
private theorem hPK_o13_2 : pluckerChunk 171 50 50 18 221 28 25 cML_o13 rIL_o13 627 40 151 3179090 134897781 = (4740750, 264807261) := by decide +kernel
private theorem hPK_o13_3 : pluckerChunk 171 50 50 18 221 28 25 cML_o13 rIL_o13 627 40 111 4740750 264807261 = (5304430, 332738271) := by decide +kernel
private theorem hPK_o13_4 : pluckerChunk 171 50 50 18 221 28 25 cML_o13 rIL_o13 627 40 71 5304430 332738271 = (5315329, 334421114) := by decide +kernel
private theorem hPK_o13_5 : pluckerChunk 171 50 50 18 221 28 25 cML_o13 rIL_o13 627 40 31 5315329 334421114 = (5315329, 334421114) := by decide +kernel
private theorem hPK_o13_6 : pluckerChunk 171 50 50 18 221 28 25 cML_o13 rIL_o13 627 31 0 5315329 334421114 = (5315329, 334421114) := by decide +kernel
private theorem hPK_o13 : pluckerUGFast 171 50 50 18 221 28 = (5315329, 334421114) := by
  apply pluckerUGFast_of_chunk hMF_o13 hsB_o13 hML_o13 hRL_o13
  rw [show 50 + 221 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o13_0]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o13_1]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o13_2]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o13_3]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o13_4]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o13_5]
  exact hPK_o13_6

private theorem oneBudget6 (h : ℕ) (hl : 3570 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨125,171,50,50,18,28,144⟩ 18 h := by
  have ht := (triStatsFast_eq 171 50 50 18).symm.trans hTS_o12
  have hr := (triRankFastB_eq 125 171 50 50 18).symm.trans hTR_o12
  have hp := (pluckerUGFast_eq 171 50 50 18 221 18 (by decide) (by decide +kernel)).symm.trans hPK_o12
  have hq := (pluckerUGFast_eq 171 50 50 18 221 28 (by decide) (by decide +kernel)).symm.trans hPK_o13
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (171 : ℕ) + 50 = 221 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

theorem budget21 (i : Fin 25) {h : ℕ} (hlo : (win i).lo ≤ h) (hhi : h ≤ (win i).hi) :
    0 < h ∧ asymSurplus (qRow21 (win i).hi) (qRow21 (win i).hi).u h := by
  have hmin : ∀ j, 1101 ≤ (win j).lo := by intro j; fin_cases j <;> decide
  have h1 := (hmin i).trans hlo
  refine ⟨by omega, ?_⟩
  fin_cases i
  · exact oneBudget0 h ((by decide : 1101 ≤ (win 0).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1101 ≤ (win 1).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1101 ≤ (win 2).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1101 ≤ (win 3).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1101 ≤ (win 4).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1101 ≤ (win 5).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1101 ≤ (win 6).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1101 ≤ (win 7).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1101 ≤ (win 8).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1101 ≤ (win 9).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1101 ≤ (win 10).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1101 ≤ (win 11).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1101 ≤ (win 12).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1101 ≤ (win 13).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1101 ≤ (win 14).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1101 ≤ (win 15).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1101 ≤ (win 16).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1101 ≤ (win 17).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1101 ≤ (win 18).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget1 h ((by decide : 3301 ≤ (win 19).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget2 h ((by decide : 3376 ≤ (win 20).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget3 h ((by decide : 3451 ≤ (win 21).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget4 h ((by decide : 3511 ≤ (win 22).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget5 h ((by decide : 3550 ≤ (win 23).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget6 h ((by decide : 3570 ≤ (win 24).lo).trans hlo) (hhi.trans (by decide))

-- Row win7.o14: S=83, D=113, w=35, t=35, u=16, g=2, A=100
private def cML_o14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 220, 235, 249, 262, 274, 285, 295, 304, 312, 319, 325, 330, 334, 337, 339]
private def rIL_o14 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333]
private theorem hMF_o14 : cFastB 35 35 16 148 35 35 = 340 := by decide +kernel
private theorem hsB_o14 : Nat.sqrt 340 = 18 := by decide +kernel
private theorem hML_o14 : buildCMid 35 35 16 148 (nmin (113 + 1) 35) 0 = cML_o14 := by decide +kernel
private theorem hRL_o14 : buildRInf 2 340 200 1 = rIL_o14 := by decide +kernel
private theorem hTS_o14 : triStatsFast 113 35 35 16 = (32810, 2131120, 738446) := by decide +kernel
private theorem hTR_o14_0 : triRankChunk 83 35 35 16 80 34 0 = 464744 := by decide +kernel
private theorem hTR_o14_1 : triRankChunk 83 35 35 16 34 0 464744 = 798503 := by decide +kernel
private theorem hTR_o14 : triRankFastB 83 113 35 35 16 = 798503 := by
  apply triRankFastB_of_chunk
  rw [show 113 + 1 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o14_0]
  exact hTR_o14_1
private theorem hPK_o14_0 : pluckerChunk 113 35 35 16 148 2 18 cML_o14 rIL_o14 340 40 143 0 0 = (538415, 3355090) := by decide +kernel
private theorem hPK_o14_1 : pluckerChunk 113 35 35 16 148 2 18 cML_o14 rIL_o14 340 40 103 538415 3355090 = (1501335, 26517769) := by decide +kernel
private theorem hPK_o14_2 : pluckerChunk 113 35 35 16 148 2 18 cML_o14 rIL_o14 340 40 63 1501335 26517769 = (1929715, 52494783) := by decide +kernel
private theorem hPK_o14_3 : pluckerChunk 113 35 35 16 148 2 18 cML_o14 rIL_o14 340 40 23 1929715 52494783 = (1963239, 55541231) := by decide +kernel
private theorem hPK_o14_4 : pluckerChunk 113 35 35 16 148 2 18 cML_o14 rIL_o14 340 23 0 1963239 55541231 = (1963239, 55541231) := by decide +kernel
private theorem hPK_o14 : pluckerUGFast 113 35 35 16 148 2 = (1963239, 55541231) := by
  apply pluckerUGFast_of_chunk hMF_o14 hsB_o14 hML_o14 hRL_o14
  rw [show 35 + 148 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o14_0]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o14_1]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o14_2]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o14_3]
  exact hPK_o14_4

-- Row win7.o15: S=83, D=113, w=35, t=35, u=16, g=20, A=100
private def cML_o15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 220, 235, 249, 262, 274, 285, 295, 304, 312, 319, 325, 330, 334, 337, 339]
private def rIL_o15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331]
private theorem hMF_o15 : cFastB 35 35 16 148 35 35 = 340 := by decide +kernel
private theorem hsB_o15 : Nat.sqrt 340 = 18 := by decide +kernel
private theorem hML_o15 : buildCMid 35 35 16 148 (nmin (113 + 1) 35) 0 = cML_o15 := by decide +kernel
private theorem hRL_o15 : buildRInf 20 340 200 1 = rIL_o15 := by decide +kernel
private theorem hTS_o15 : triStatsFast 113 35 35 16 = (32810, 2131120, 738446) := by decide +kernel
private theorem hTR_o15_0 : triRankChunk 83 35 35 16 80 34 0 = 464744 := by decide +kernel
private theorem hTR_o15_1 : triRankChunk 83 35 35 16 34 0 464744 = 798503 := by decide +kernel
private theorem hTR_o15 : triRankFastB 83 113 35 35 16 = 798503 := by
  apply triRankFastB_of_chunk
  rw [show 113 + 1 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o15_0]
  exact hTR_o15_1
private theorem hPK_o15_0 : pluckerChunk 113 35 35 16 148 20 18 cML_o15 rIL_o15 340 40 143 0 0 = (433126, 10628001) := by decide +kernel
private theorem hPK_o15_1 : pluckerChunk 113 35 35 16 148 20 18 cML_o15 rIL_o15 340 40 103 433126 10628001 = (1074886, 40678001) := by decide +kernel
private theorem hPK_o15_2 : pluckerChunk 113 35 35 16 148 20 18 cML_o15 rIL_o15 340 40 63 1074886 40678001 = (1204817, 51078590) := by decide +kernel
private theorem hPK_o15_3 : pluckerChunk 113 35 35 16 148 20 18 cML_o15 rIL_o15 340 40 23 1204817 51078590 = (1204817, 51078590) := by decide +kernel
private theorem hPK_o15_4 : pluckerChunk 113 35 35 16 148 20 18 cML_o15 rIL_o15 340 23 0 1204817 51078590 = (1204817, 51078590) := by decide +kernel
private theorem hPK_o15 : pluckerUGFast 113 35 35 16 148 20 = (1204817, 51078590) := by
  apply pluckerUGFast_of_chunk hMF_o15 hsB_o15 hML_o15 hRL_o15
  rw [show 35 + 148 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o15_0]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o15_1]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o15_2]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o15_3]
  exact hPK_o15_4

private theorem oneBudget7 (h : ℕ) (hl : 1101 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨83,113,35,35,16,20,100⟩ 2 h := by
  have ht := (triStatsFast_eq 113 35 35 16).symm.trans hTS_o14
  have hr := (triRankFastB_eq 83 113 35 35 16).symm.trans hTR_o14
  have hp := (pluckerUGFast_eq 113 35 35 16 148 2 (by decide) (by decide +kernel)).symm.trans hPK_o14
  have hq := (pluckerUGFast_eq 113 35 35 16 148 20 (by decide) (by decide +kernel)).symm.trans hPK_o15
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (113 : ℕ) + 35 = 148 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win8.o16: S=81, D=110, w=34, t=34, u=15, g=2, A=104
private def cML_o16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_o16 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315]
private theorem hMF_o16 : cFastB 34 34 15 144 34 34 = 320 := by decide +kernel
private theorem hsB_o16 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem hML_o16 : buildCMid 34 34 15 144 (nmin (110 + 1) 34) 0 = cML_o16 := by decide +kernel
private theorem hRL_o16 : buildRInf 2 320 200 1 = rIL_o16 := by decide +kernel
private theorem hTS_o16 : triStatsFast 110 34 34 15 = (30080, 1901360, 655600) := by decide +kernel
private theorem hTR_o16_0 : triRankChunk 81 34 34 15 80 31 0 = 450524 := by decide +kernel
private theorem hTR_o16_1 : triRankChunk 81 34 34 15 31 0 450524 = 717339 := by decide +kernel
private theorem hTR_o16 : triRankFastB 81 110 34 34 15 = 717339 := by
  apply triRankFastB_of_chunk
  rw [show 110 + 1 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o16_0]
  exact hTR_o16_1
private theorem hPK_o16_0 : pluckerChunk 110 34 34 15 144 2 17 cML_o16 rIL_o16 320 40 138 0 0 = (512061, 3245213) := by decide +kernel
private theorem hPK_o16_1 : pluckerChunk 110 34 34 15 144 2 17 cML_o16 rIL_o16 320 40 98 512061 3245213 = (1372806, 24738210) := by decide +kernel
private theorem hPK_o16_2 : pluckerChunk 110 34 34 15 144 2 17 cML_o16 rIL_o16 320 40 58 1372806 24738210 = (1729132, 46594614) := by decide +kernel
private theorem hPK_o16_3 : pluckerChunk 110 34 34 15 144 2 17 cML_o16 rIL_o16 320 40 18 1729132 46594614 = (1747917, 48307108) := by decide +kernel
private theorem hPK_o16_4 : pluckerChunk 110 34 34 15 144 2 17 cML_o16 rIL_o16 320 18 0 1747917 48307108 = (1747917, 48307108) := by decide +kernel
private theorem hPK_o16 : pluckerUGFast 110 34 34 15 144 2 = (1747917, 48307108) := by
  apply pluckerUGFast_of_chunk hMF_o16 hsB_o16 hML_o16 hRL_o16
  rw [show 34 + 144 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o16_0]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o16_1]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o16_2]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o16_3]
  exact hPK_o16_4

-- Row win8.o17: S=81, D=110, w=34, t=34, u=15, g=20, A=104
private def cML_o17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_o17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300]
private theorem hMF_o17 : cFastB 34 34 15 144 34 34 = 320 := by decide +kernel
private theorem hsB_o17 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem hML_o17 : buildCMid 34 34 15 144 (nmin (110 + 1) 34) 0 = cML_o17 := by decide +kernel
private theorem hRL_o17 : buildRInf 20 320 200 1 = rIL_o17 := by decide +kernel
private theorem hTS_o17 : triStatsFast 110 34 34 15 = (30080, 1901360, 655600) := by decide +kernel
private theorem hTR_o17_0 : triRankChunk 81 34 34 15 80 31 0 = 450524 := by decide +kernel
private theorem hTR_o17_1 : triRankChunk 81 34 34 15 31 0 450524 = 717339 := by decide +kernel
private theorem hTR_o17 : triRankFastB 81 110 34 34 15 = 717339 := by
  apply triRankFastB_of_chunk
  rw [show 110 + 1 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o17_0]
  exact hTR_o17_1
private theorem hPK_o17_0 : pluckerChunk 110 34 34 15 144 20 17 cML_o17 rIL_o17 320 40 138 0 0 = (408014, 10099201) := by decide +kernel
private theorem hPK_o17_1 : pluckerChunk 110 34 34 15 144 20 17 cML_o17 rIL_o17 320 40 98 408014 10099201 = (968214, 36729601) := by decide +kernel
private theorem hPK_o17_2 : pluckerChunk 110 34 34 15 144 20 17 cML_o17 rIL_o17 320 40 58 968214 36729601 = (1062364, 44257645) := by decide +kernel
private theorem hPK_o17_3 : pluckerChunk 110 34 34 15 144 20 17 cML_o17 rIL_o17 320 40 18 1062364 44257645 = (1062364, 44257645) := by decide +kernel
private theorem hPK_o17_4 : pluckerChunk 110 34 34 15 144 20 17 cML_o17 rIL_o17 320 18 0 1062364 44257645 = (1062364, 44257645) := by decide +kernel
private theorem hPK_o17 : pluckerUGFast 110 34 34 15 144 20 = (1062364, 44257645) := by
  apply pluckerUGFast_of_chunk hMF_o17 hsB_o17 hML_o17 hRL_o17
  rw [show 34 + 144 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o17_0]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o17_1]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o17_2]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o17_3]
  exact hPK_o17_4

private theorem oneBudget8 (h : ℕ) (hl : 1201 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨81,110,34,34,15,20,104⟩ 2 h := by
  have ht := (triStatsFast_eq 110 34 34 15).symm.trans hTS_o16
  have hr := (triRankFastB_eq 81 110 34 34 15).symm.trans hTR_o16
  have hp := (pluckerUGFast_eq 110 34 34 15 144 2 (by decide) (by decide +kernel)).symm.trans hPK_o16
  have hq := (pluckerUGFast_eq 110 34 34 15 144 20 (by decide) (by decide +kernel)).symm.trans hPK_o17
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (110 : ℕ) + 34 = 144 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win9.o18: S=81, D=110, w=34, t=34, u=15, g=1, A=91
private def cML_o18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_o18 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303]
private theorem hMF_o18 : cFastB 34 34 15 144 34 34 = 320 := by decide +kernel
private theorem hsB_o18 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem hML_o18 : buildCMid 34 34 15 144 (nmin (110 + 1) 34) 0 = cML_o18 := by decide +kernel
private theorem hRL_o18 : buildRInf 1 320 200 1 = rIL_o18 := by decide +kernel
private theorem hTS_o18 : triStatsFast 110 34 34 15 = (30080, 1901360, 655600) := by decide +kernel
private theorem hTR_o18_0 : triRankChunk 81 34 34 15 80 31 0 = 450524 := by decide +kernel
private theorem hTR_o18_1 : triRankChunk 81 34 34 15 31 0 450524 = 717339 := by decide +kernel
private theorem hTR_o18 : triRankFastB 81 110 34 34 15 = 717339 := by
  apply triRankFastB_of_chunk
  rw [show 110 + 1 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o18_0]
  exact hTR_o18_1
private theorem hPK_o18_0 : pluckerChunk 110 34 34 15 144 1 17 cML_o18 rIL_o18 320 40 138 0 0 = (518011, 2739023) := by decide +kernel
private theorem hPK_o18_1 : pluckerChunk 110 34 34 15 144 1 17 cML_o18 rIL_o18 320 40 98 518011 2739023 = (1406616, 23102079) := by decide +kernel
private theorem hPK_o18_2 : pluckerChunk 110 34 34 15 144 1 17 cML_o18 rIL_o18 320 40 58 1406616 23102079 = (1793441, 46009837) := by decide +kernel
private theorem hPK_o18_3 : pluckerChunk 110 34 34 15 144 1 17 cML_o18 rIL_o18 320 40 18 1793441 46009837 = (1820248, 48400598) := by decide +kernel
private theorem hPK_o18_4 : pluckerChunk 110 34 34 15 144 1 17 cML_o18 rIL_o18 320 18 0 1820248 48400598 = (1820248, 48400598) := by decide +kernel
private theorem hPK_o18 : pluckerUGFast 110 34 34 15 144 1 = (1820248, 48400598) := by
  apply pluckerUGFast_of_chunk hMF_o18 hsB_o18 hML_o18 hRL_o18
  rw [show 34 + 144 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o18_0]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o18_1]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o18_2]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o18_3]
  exact hPK_o18_4

-- Row win9.o19: S=81, D=110, w=34, t=34, u=15, g=22, A=91
private def cML_o19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_o19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300]
private theorem hMF_o19 : cFastB 34 34 15 144 34 34 = 320 := by decide +kernel
private theorem hsB_o19 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem hML_o19 : buildCMid 34 34 15 144 (nmin (110 + 1) 34) 0 = cML_o19 := by decide +kernel
private theorem hRL_o19 : buildRInf 22 320 200 1 = rIL_o19 := by decide +kernel
private theorem hTS_o19 : triStatsFast 110 34 34 15 = (30080, 1901360, 655600) := by decide +kernel
private theorem hTR_o19_0 : triRankChunk 81 34 34 15 80 31 0 = 450524 := by decide +kernel
private theorem hTR_o19_1 : triRankChunk 81 34 34 15 31 0 450524 = 717339 := by decide +kernel
private theorem hTR_o19 : triRankFastB 81 110 34 34 15 = 717339 := by
  apply triRankFastB_of_chunk
  rw [show 110 + 1 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o19_0]
  exact hTR_o19_1
private theorem hPK_o19_0 : pluckerChunk 110 34 34 15 144 22 17 cML_o19 rIL_o19 320 40 138 0 0 = (396734, 10613497) := by decide +kernel
private theorem hPK_o19_1 : pluckerChunk 110 34 34 15 144 22 17 cML_o19 rIL_o19 320 40 98 396734 10613497 = (931334, 37027097) := by decide +kernel
private theorem hPK_o19_2 : pluckerChunk 110 34 34 15 144 22 17 cML_o19 rIL_o19 320 40 58 931334 37027097 = (1010914, 43507681) := by decide +kernel
private theorem hPK_o19_3 : pluckerChunk 110 34 34 15 144 22 17 cML_o19 rIL_o19 320 40 18 1010914 43507681 = (1010914, 43507681) := by decide +kernel
private theorem hPK_o19_4 : pluckerChunk 110 34 34 15 144 22 17 cML_o19 rIL_o19 320 18 0 1010914 43507681 = (1010914, 43507681) := by decide +kernel
private theorem hPK_o19 : pluckerUGFast 110 34 34 15 144 22 = (1010914, 43507681) := by
  apply pluckerUGFast_of_chunk hMF_o19 hsB_o19 hML_o19 hRL_o19
  rw [show 34 + 144 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o19_0]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o19_1]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o19_2]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o19_3]
  exact hPK_o19_4

private theorem oneBudget9 (h : ℕ) (hl : 1276 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨81,110,34,34,15,22,91⟩ 1 h := by
  have ht := (triStatsFast_eq 110 34 34 15).symm.trans hTS_o18
  have hr := (triRankFastB_eq 81 110 34 34 15).symm.trans hTR_o18
  have hp := (pluckerUGFast_eq 110 34 34 15 144 1 (by decide) (by decide +kernel)).symm.trans hPK_o18
  have hq := (pluckerUGFast_eq 110 34 34 15 144 22 (by decide) (by decide +kernel)).symm.trans hPK_o19
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (110 : ℕ) + 34 = 144 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win10.o20: S=74, D=101, w=31, t=31, u=14, g=1, A=83
private def cML_o20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 179, 192, 204, 215, 225, 234, 242, 249, 255, 260, 264, 267, 269]
private def rIL_o20 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem hMF_o20 : cFastB 31 31 14 132 31 31 = 270 := by decide +kernel
private theorem hsB_o20 : Nat.sqrt 270 = 16 := by decide +kernel
private theorem hML_o20 : buildCMid 31 31 14 132 (nmin (101 + 1) 31) 0 = cML_o20 := by decide +kernel
private theorem hRL_o20 : buildRInf 1 270 200 1 = rIL_o20 := by decide +kernel
private theorem hTS_o20 : triStatsFast 101 31 31 14 = (23355, 1354275, 464740) := by decide +kernel
private theorem hTR_o20_0 : triRankChunk 74 31 31 14 80 22 0 = 394295 := by decide +kernel
private theorem hTR_o20_1 : triRankChunk 74 31 31 14 22 0 394295 = 506540 := by decide +kernel
private theorem hTR_o20 : triRankFastB 74 101 31 31 14 = 506540 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o20_0]
  exact hTR_o20_1
private theorem hPK_o20_0 : pluckerChunk 101 31 31 14 132 1 16 cML_o20 rIL_o20 270 40 123 0 0 = (439871, 2463668) := by decide +kernel
private theorem hPK_o20_1 : pluckerChunk 101 31 31 14 132 1 16 cML_o20 rIL_o20 270 40 83 439871 2463668 = (1076350, 18635863) := by decide +kernel
private theorem hPK_o20_2 : pluckerChunk 101 31 31 14 132 1 16 cML_o20 rIL_o20 270 40 43 1076350 18635863 = (1289505, 31557600) := by decide +kernel
private theorem hPK_o20_3 : pluckerChunk 101 31 31 14 132 1 16 cML_o20 rIL_o20 270 40 3 1289505 31557600 = (1292070, 31789083) := by decide +kernel
private theorem hPK_o20_4 : pluckerChunk 101 31 31 14 132 1 16 cML_o20 rIL_o20 270 3 0 1292070 31789083 = (1292070, 31789083) := by decide +kernel
private theorem hPK_o20 : pluckerUGFast 101 31 31 14 132 1 = (1292070, 31789083) := by
  apply pluckerUGFast_of_chunk hMF_o20 hsB_o20 hML_o20 hRL_o20
  rw [show 31 + 132 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o20_0]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o20_1]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o20_2]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o20_3]
  exact hPK_o20_4

-- Row win10.o21: S=74, D=101, w=31, t=31, u=14, g=16, A=83
private def cML_o21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 179, 192, 204, 215, 225, 234, 242, 249, 255, 260, 264, 267, 269]
private def rIL_o21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268]
private theorem hMF_o21 : cFastB 31 31 14 132 31 31 = 270 := by decide +kernel
private theorem hsB_o21 : Nat.sqrt 270 = 16 := by decide +kernel
private theorem hML_o21 : buildCMid 31 31 14 132 (nmin (101 + 1) 31) 0 = cML_o21 := by decide +kernel
private theorem hRL_o21 : buildRInf 16 270 200 1 = rIL_o21 := by decide +kernel
private theorem hTS_o21 : triStatsFast 101 31 31 14 = (23355, 1354275, 464740) := by decide +kernel
private theorem hTR_o21_0 : triRankChunk 74 31 31 14 80 22 0 = 394295 := by decide +kernel
private theorem hTR_o21_1 : triRankChunk 74 31 31 14 22 0 394295 = 506540 := by decide +kernel
private theorem hTR_o21 : triRankFastB 74 101 31 31 14 = 506540 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o21_0]
  exact hTR_o21_1
private theorem hPK_o21_0 : pluckerChunk 101 31 31 14 132 16 16 cML_o21 rIL_o21 270 40 123 0 0 = (355432, 7630740) := by decide +kernel
private theorem hPK_o21_1 : pluckerChunk 101 31 31 14 132 16 16 cML_o21 rIL_o21 270 40 83 355432 7630740 = (761992, 26190280) := by decide +kernel
private theorem hPK_o21_2 : pluckerChunk 101 31 31 14 132 16 16 cML_o21 rIL_o21 270 40 43 761992 26190280 = (806712, 29620337) := by decide +kernel
private theorem hPK_o21_3 : pluckerChunk 101 31 31 14 132 16 16 cML_o21 rIL_o21 270 40 3 806712 29620337 = (806712, 29620337) := by decide +kernel
private theorem hPK_o21_4 : pluckerChunk 101 31 31 14 132 16 16 cML_o21 rIL_o21 270 3 0 806712 29620337 = (806712, 29620337) := by decide +kernel
private theorem hPK_o21 : pluckerUGFast 101 31 31 14 132 16 = (806712, 29620337) := by
  apply pluckerUGFast_of_chunk hMF_o21 hsB_o21 hML_o21 hRL_o21
  rw [show 31 + 132 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o21_0]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o21_1]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o21_2]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o21_3]
  exact hPK_o21_4

private theorem oneBudget10 (h : ℕ) (hl : 1401 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨74,101,31,31,14,16,83⟩ 1 h := by
  have ht := (triStatsFast_eq 101 31 31 14).symm.trans hTS_o20
  have hr := (triRankFastB_eq 74 101 31 31 14).symm.trans hTR_o20
  have hp := (pluckerUGFast_eq 101 31 31 14 132 1 (by decide) (by decide +kernel)).symm.trans hPK_o20
  have hq := (pluckerUGFast_eq 101 31 31 14 132 16 (by decide) (by decide +kernel)).symm.trans hPK_o21
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (101 : ℕ) + 31 = 132 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win11.o22: S=77, D=104, w=32, t=32, u=15, g=2, A=84
private def cML_o22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 183, 197, 210, 222, 233, 243, 252, 260, 267, 273, 278, 282, 285, 287]
private def rIL_o22 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280]
private theorem hMF_o22 : cFastB 32 32 15 136 32 32 = 288 := by decide +kernel
private theorem hsB_o22 : Nat.sqrt 288 = 16 := by decide +kernel
private theorem hML_o22 : buildCMid 32 32 15 136 (nmin (104 + 1) 32) 0 = cML_o22 := by decide +kernel
private theorem hRL_o22 : buildRInf 2 288 200 1 = rIL_o22 := by decide +kernel
private theorem hTS_o22 : triStatsFast 104 32 32 15 = (25632, 1530984, 527960) := by decide +kernel
private theorem hTR_o22_0 : triRankChunk 77 32 32 15 80 25 0 = 427145 := by decide +kernel
private theorem hTR_o22_1 : triRankChunk 77 32 32 15 25 0 427145 = 586067 := by decide +kernel
private theorem hTR_o22 : triRankFastB 77 104 32 32 15 = 586067 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o22_0]
  exact hTR_o22_1
private theorem hPK_o22_0 : pluckerChunk 104 32 32 15 136 2 16 cML_o22 rIL_o22 288 40 128 0 0 = (461781, 3024930) := by decide +kernel
private theorem hPK_o22_1 : pluckerChunk 104 32 32 15 136 2 16 cML_o22 rIL_o22 288 40 88 461781 3024930 = (1156401, 21500054) := by decide +kernel
private theorem hPK_o22_2 : pluckerChunk 104 32 32 15 136 2 16 cML_o22 rIL_o22 288 40 48 1156401 21500054 = (1397702, 36498694) := by decide +kernel
private theorem hPK_o22_3 : pluckerChunk 104 32 32 15 136 2 16 cML_o22 rIL_o22 288 40 8 1397702 36498694 = (1401675, 36863424) := by decide +kernel
private theorem hPK_o22_4 : pluckerChunk 104 32 32 15 136 2 16 cML_o22 rIL_o22 288 8 0 1401675 36863424 = (1401675, 36863424) := by decide +kernel
private theorem hPK_o22 : pluckerUGFast 104 32 32 15 136 2 = (1401675, 36863424) := by
  apply pluckerUGFast_of_chunk hMF_o22 hsB_o22 hML_o22 hRL_o22
  rw [show 32 + 136 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o22_0]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o22_1]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o22_2]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o22_3]
  exact hPK_o22_4

-- Row win11.o23: S=77, D=104, w=32, t=32, u=15, g=16, A=84
private def cML_o23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 183, 197, 210, 222, 233, 243, 252, 260, 267, 273, 278, 282, 285, 287]
private def rIL_o23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268]
private theorem hMF_o23 : cFastB 32 32 15 136 32 32 = 288 := by decide +kernel
private theorem hsB_o23 : Nat.sqrt 288 = 16 := by decide +kernel
private theorem hML_o23 : buildCMid 32 32 15 136 (nmin (104 + 1) 32) 0 = cML_o23 := by decide +kernel
private theorem hRL_o23 : buildRInf 16 288 200 1 = rIL_o23 := by decide +kernel
private theorem hTS_o23 : triStatsFast 104 32 32 15 = (25632, 1530984, 527960) := by decide +kernel
private theorem hTR_o23_0 : triRankChunk 77 32 32 15 80 25 0 = 427145 := by decide +kernel
private theorem hTR_o23_1 : triRankChunk 77 32 32 15 25 0 427145 = 586067 := by decide +kernel
private theorem hTR_o23 : triRankFastB 77 104 32 32 15 = 586067 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o23_0]
  exact hTR_o23_1
private theorem hPK_o23_0 : pluckerChunk 104 32 32 15 136 16 16 cML_o23 rIL_o23 288 40 128 0 0 = (381849, 8092923) := by decide +kernel
private theorem hPK_o23_1 : pluckerChunk 104 32 32 15 136 16 16 cML_o23 rIL_o23 288 40 88 381849 8092923 = (855009, 29386243) := by decide +kernel
private theorem hPK_o23_2 : pluckerChunk 104 32 32 15 136 16 16 cML_o23 rIL_o23 288 40 48 855009 29386243 = (922040, 34529103) := by decide +kernel
private theorem hPK_o23_3 : pluckerChunk 104 32 32 15 136 16 16 cML_o23 rIL_o23 288 40 8 922040 34529103 = (922040, 34529103) := by decide +kernel
private theorem hPK_o23_4 : pluckerChunk 104 32 32 15 136 16 16 cML_o23 rIL_o23 288 8 0 922040 34529103 = (922040, 34529103) := by decide +kernel
private theorem hPK_o23 : pluckerUGFast 104 32 32 15 136 16 = (922040, 34529103) := by
  apply pluckerUGFast_of_chunk hMF_o23 hsB_o23 hML_o23 hRL_o23
  rw [show 32 + 136 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o23_0]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o23_1]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o23_2]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o23_3]
  exact hPK_o23_4

private theorem oneBudget11 (h : ℕ) (hl : 1481 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨77,104,32,32,15,16,84⟩ 2 h := by
  have ht := (triStatsFast_eq 104 32 32 15).symm.trans hTS_o22
  have hr := (triRankFastB_eq 77 104 32 32 15).symm.trans hTR_o22
  have hp := (pluckerUGFast_eq 104 32 32 15 136 2 (by decide) (by decide +kernel)).symm.trans hPK_o22
  have hq := (pluckerUGFast_eq 104 32 32 15 136 16 (by decide) (by decide +kernel)).symm.trans hPK_o23
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (104 : ℕ) + 32 = 136 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win12.o24: S=74, D=101, w=32, t=32, u=15, g=2, A=93
private def cML_o24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 183, 197, 210, 222, 233, 243, 252, 260, 267, 273, 278, 282, 285, 287]
private def rIL_o24 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280]
private theorem hMF_o24 : cFastB 32 32 15 133 32 32 = 288 := by decide +kernel
private theorem hsB_o24 : Nat.sqrt 288 = 16 := by decide +kernel
private theorem hML_o24 : buildCMid 32 32 15 133 (nmin (101 + 1) 32) 0 = cML_o24 := by decide +kernel
private theorem hRL_o24 : buildRInf 2 288 200 1 = rIL_o24 := by decide +kernel
private theorem hTS_o24 : triStatsFast 101 32 32 15 = (24768, 1441992, 509696) := by decide +kernel
private theorem hTR_o24_0 : triRankChunk 74 32 32 15 80 22 0 = 420442 := by decide +kernel
private theorem hTR_o24_1 : triRankChunk 74 32 32 15 22 0 420442 = 534227 := by decide +kernel
private theorem hTR_o24 : triRankFastB 74 101 32 32 15 = 534227 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o24_0]
  exact hTR_o24_1
private theorem hPK_o24_0 : pluckerChunk 101 32 32 15 133 2 16 cML_o24 rIL_o24 288 40 125 0 0 = (445485, 2918313) := by decide +kernel
private theorem hPK_o24_1 : pluckerChunk 101 32 32 15 133 2 16 cML_o24 rIL_o24 288 40 85 445485 2918313 = (1105545, 20401457) := by decide +kernel
private theorem hPK_o24_2 : pluckerChunk 101 32 32 15 133 2 16 cML_o24 rIL_o24 288 40 45 1105545 20401457 = (1315415, 33299189) := by decide +kernel
private theorem hPK_o24_3 : pluckerChunk 101 32 32 15 133 2 16 cML_o24 rIL_o24 288 40 5 1315415 33299189 = (1317051, 33448947) := by decide +kernel
private theorem hPK_o24_4 : pluckerChunk 101 32 32 15 133 2 16 cML_o24 rIL_o24 288 5 0 1317051 33448947 = (1317051, 33448947) := by decide +kernel
private theorem hPK_o24 : pluckerUGFast 101 32 32 15 133 2 = (1317051, 33448947) := by
  apply pluckerUGFast_of_chunk hMF_o24 hsB_o24 hML_o24 hRL_o24
  rw [show 32 + 133 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o24_0]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o24_1]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o24_2]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o24_3]
  exact hPK_o24_4

-- Row win12.o25: S=74, D=101, w=32, t=32, u=15, g=18, A=93
private def cML_o25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 183, 197, 210, 222, 233, 243, 252, 260, 267, 273, 278, 282, 285, 287]
private def rIL_o25 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem hMF_o25 : cFastB 32 32 15 133 32 32 = 288 := by decide +kernel
private theorem hsB_o25 : Nat.sqrt 288 = 16 := by decide +kernel
private theorem hML_o25 : buildCMid 32 32 15 133 (nmin (101 + 1) 32) 0 = cML_o25 := by decide +kernel
private theorem hRL_o25 : buildRInf 18 288 200 1 = rIL_o25 := by decide +kernel
private theorem hTS_o25 : triStatsFast 101 32 32 15 = (24768, 1441992, 509696) := by decide +kernel
private theorem hTR_o25_0 : triRankChunk 74 32 32 15 80 22 0 = 420442 := by decide +kernel
private theorem hTR_o25_1 : triRankChunk 74 32 32 15 22 0 420442 = 534227 := by decide +kernel
private theorem hTR_o25 : triRankFastB 74 101 32 32 15 = 534227 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o25_0]
  exact hTR_o25_1
private theorem hPK_o25_0 : pluckerChunk 101 32 32 15 133 18 16 cML_o25 rIL_o25 288 40 125 0 0 = (354655, 8226296) := by decide +kernel
private theorem hPK_o25_1 : pluckerChunk 101 32 32 15 133 18 16 cML_o25 rIL_o25 288 40 85 354655 8226296 = (770055, 27588816) := by decide +kernel
private theorem hPK_o25_2 : pluckerChunk 101 32 32 15 133 18 16 cML_o25 rIL_o25 288 40 45 770055 27588816 = (810254, 30705021) := by decide +kernel
private theorem hPK_o25_3 : pluckerChunk 101 32 32 15 133 18 16 cML_o25 rIL_o25 288 40 5 810254 30705021 = (810254, 30705021) := by decide +kernel
private theorem hPK_o25_4 : pluckerChunk 101 32 32 15 133 18 16 cML_o25 rIL_o25 288 5 0 810254 30705021 = (810254, 30705021) := by decide +kernel
private theorem hPK_o25 : pluckerUGFast 101 32 32 15 133 18 = (810254, 30705021) := by
  apply pluckerUGFast_of_chunk hMF_o25 hsB_o25 hML_o25 hRL_o25
  rw [show 32 + 133 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o25_0]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o25_1]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o25_2]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o25_3]
  exact hPK_o25_4

private theorem oneBudget12 (h : ℕ) (hl : 1561 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨74,101,32,32,15,18,93⟩ 2 h := by
  have ht := (triStatsFast_eq 101 32 32 15).symm.trans hTS_o24
  have hr := (triRankFastB_eq 74 101 32 32 15).symm.trans hTR_o24
  have hp := (pluckerUGFast_eq 101 32 32 15 133 2 (by decide) (by decide +kernel)).symm.trans hPK_o24
  have hq := (pluckerUGFast_eq 101 32 32 15 133 18 (by decide) (by decide +kernel)).symm.trans hPK_o25
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (101 : ℕ) + 32 = 133 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win13.o26: S=70, D=95, w=29, t=29, u=13, g=1, A=94
private def cML_o26 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_o26 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237]
private theorem hMF_o26 : cFastB 29 29 13 124 29 29 = 238 := by decide +kernel
private theorem hsB_o26 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem hML_o26 : buildCMid 29 29 13 124 (nmin (95 + 1) 29) 0 = cML_o26 := by decide +kernel
private theorem hRL_o26 : buildRInf 1 238 200 1 = rIL_o26 := by decide +kernel
private theorem hTS_o26 : triStatsFast 95 29 29 13 = (19397, 1057196, 360675) := by decide +kernel
private theorem hTR_o26_0 : triRankChunk 70 29 29 13 80 16 0 = 353924 := by decide +kernel
private theorem hTR_o26_1 : triRankChunk 70 29 29 13 16 0 353924 = 401643 := by decide +kernel
private theorem hTR_o26 : triRankFastB 70 95 29 29 13 = 401643 := by
  apply triRankFastB_of_chunk
  rw [show 95 + 1 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o26_0]
  exact hTR_o26_1
private theorem hPK_o26_0 : pluckerChunk 95 29 29 13 124 1 15 cML_o26 rIL_o26 238 40 113 0 0 = (385617, 2277048) := by decide +kernel
private theorem hPK_o26_1 : pluckerChunk 95 29 29 13 124 1 15 cML_o26 rIL_o26 238 40 73 385617 2277048 = (878612, 15668932) := by decide +kernel
private theorem hPK_o26_2 : pluckerChunk 95 29 29 13 124 1 15 cML_o26 rIL_o26 238 40 33 878612 15668932 = (1005903, 23420958) := by decide +kernel
private theorem hPK_o26_3 : pluckerChunk 95 29 29 13 124 1 15 cML_o26 rIL_o26 238 33 0 1005903 23420958 = (1005921, 23422631) := by decide +kernel
private theorem hPK_o26 : pluckerUGFast 95 29 29 13 124 1 = (1005921, 23422631) := by
  apply pluckerUGFast_of_chunk hMF_o26 hsB_o26 hML_o26 hRL_o26
  rw [show 29 + 124 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o26_0]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o26_1]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o26_2]
  exact hPK_o26_3

-- Row win13.o27: S=70, D=95, w=29, t=29, u=13, g=18, A=94
private def cML_o27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_o27 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217]
private theorem hMF_o27 : cFastB 29 29 13 124 29 29 = 238 := by decide +kernel
private theorem hsB_o27 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem hML_o27 : buildCMid 29 29 13 124 (nmin (95 + 1) 29) 0 = cML_o27 := by decide +kernel
private theorem hRL_o27 : buildRInf 18 238 200 1 = rIL_o27 := by decide +kernel
private theorem hTS_o27 : triStatsFast 95 29 29 13 = (19397, 1057196, 360675) := by decide +kernel
private theorem hTR_o27_0 : triRankChunk 70 29 29 13 80 16 0 = 353924 := by decide +kernel
private theorem hTR_o27_1 : triRankChunk 70 29 29 13 16 0 353924 = 401643 := by decide +kernel
private theorem hTR_o27 : triRankFastB 70 95 29 29 13 = 401643 := by
  apply triRankFastB_of_chunk
  rw [show 95 + 1 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o27_0]
  exact hTR_o27_1
private theorem hPK_o27_0 : pluckerChunk 95 29 29 13 124 18 15 cML_o27 rIL_o27 238 40 113 0 0 = (294515, 7076621) := by decide +kernel
private theorem hPK_o27_1 : pluckerChunk 95 29 29 13 124 18 15 cML_o27 rIL_o27 238 40 73 294515 7076621 = (569320, 20378800) := by decide +kernel
private theorem hPK_o27_2 : pluckerChunk 95 29 29 13 124 18 15 cML_o27 rIL_o27 238 40 33 569320 20378800 = (580751, 21275861) := by decide +kernel
private theorem hPK_o27_3 : pluckerChunk 95 29 29 13 124 18 15 cML_o27 rIL_o27 238 33 0 580751 21275861 = (580751, 21275861) := by decide +kernel
private theorem hPK_o27 : pluckerUGFast 95 29 29 13 124 18 = (580751, 21275861) := by
  apply pluckerUGFast_of_chunk hMF_o27 hsB_o27 hML_o27 hRL_o27
  rw [show 29 + 124 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o27_0]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o27_1]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o27_2]
  exact hPK_o27_3

private theorem oneBudget13 (h : ℕ) (hl : 1661 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨70,95,29,29,13,18,94⟩ 1 h := by
  have ht := (triStatsFast_eq 95 29 29 13).symm.trans hTS_o26
  have hr := (triRankFastB_eq 70 95 29 29 13).symm.trans hTR_o26
  have hp := (pluckerUGFast_eq 95 29 29 13 124 1 (by decide) (by decide +kernel)).symm.trans hPK_o26
  have hq := (pluckerUGFast_eq 95 29 29 13 124 18 (by decide) (by decide +kernel)).symm.trans hPK_o27
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (95 : ℕ) + 29 = 124 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win14.o28: S=72, D=98, w=30, t=30, u=13, g=2, A=94
private def cML_o28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_o28 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247]
private theorem hMF_o28 : cFastB 30 30 13 128 30 30 = 252 := by decide +kernel
private theorem hsB_o28 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_o28 : buildCMid 30 30 13 128 (nmin (98 + 1) 30) 0 = cML_o28 := by decide +kernel
private theorem hRL_o28 : buildRInf 2 252 200 1 = rIL_o28 := by decide +kernel
private theorem hTS_o28 : triStatsFast 98 30 30 13 = (21168, 1190553, 406014) := by decide +kernel
private theorem hTR_o28_0 : triRankChunk 72 30 30 13 80 19 0 = 372920 := by decide +kernel
private theorem hTR_o28_1 : triRankChunk 72 30 30 13 19 0 372920 = 448746 := by decide +kernel
private theorem hTR_o28 : triRankFastB 72 98 30 30 13 = 448746 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o28_0]
  exact hTR_o28_1
private theorem hPK_o28_0 : pluckerChunk 98 30 30 13 128 2 15 cML_o28 rIL_o28 252 40 118 0 0 = (405179, 2798932) := by decide +kernel
private theorem hPK_o28_1 : pluckerChunk 98 30 30 13 128 2 15 cML_o28 rIL_o28 252 40 78 405179 2798932 = (939860, 18031451) := by decide +kernel
private theorem hPK_o28_2 : pluckerChunk 98 30 30 13 128 2 15 cML_o28 rIL_o28 252 40 38 939860 18031451 = (1084581, 27095292) := by decide +kernel
private theorem hPK_o28_3 : pluckerChunk 98 30 30 13 128 2 15 cML_o28 rIL_o28 252 38 0 1084581 27095292 = (1084674, 27104050) := by decide +kernel
private theorem hPK_o28 : pluckerUGFast 98 30 30 13 128 2 = (1084674, 27104050) := by
  apply pluckerUGFast_of_chunk hMF_o28 hsB_o28 hML_o28 hRL_o28
  rw [show 30 + 128 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o28_0]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o28_1]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o28_2]
  exact hPK_o28_3

-- Row win14.o29: S=72, D=98, w=30, t=30, u=13, g=18, A=94
private def cML_o29 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_o29 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243]
private theorem hMF_o29 : cFastB 30 30 13 128 30 30 = 252 := by decide +kernel
private theorem hsB_o29 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_o29 : buildCMid 30 30 13 128 (nmin (98 + 1) 30) 0 = cML_o29 := by decide +kernel
private theorem hRL_o29 : buildRInf 18 252 200 1 = rIL_o29 := by decide +kernel
private theorem hTS_o29 : triStatsFast 98 30 30 13 = (21168, 1190553, 406014) := by decide +kernel
private theorem hTR_o29_0 : triRankChunk 72 30 30 13 80 19 0 = 372920 := by decide +kernel
private theorem hTR_o29_1 : triRankChunk 72 30 30 13 19 0 372920 = 448746 := by decide +kernel
private theorem hTR_o29 : triRankFastB 72 98 30 30 13 = 448746 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o29_0]
  exact hTR_o29_1
private theorem hPK_o29_0 : pluckerChunk 98 30 30 13 128 18 15 cML_o29 rIL_o29 252 40 118 0 0 = (318308, 7562223) := by decide +kernel
private theorem hPK_o29_1 : pluckerChunk 98 30 30 13 128 18 15 cML_o29 rIL_o29 252 40 78 318308 7562223 = (643028, 23156457) := by decide +kernel
private theorem hPK_o29_2 : pluckerChunk 98 30 30 13 128 18 15 cML_o29 rIL_o29 252 40 38 643028 23156457 = (664169, 24812913) := by decide +kernel
private theorem hPK_o29_3 : pluckerChunk 98 30 30 13 128 18 15 cML_o29 rIL_o29 252 38 0 664169 24812913 = (664169, 24812913) := by decide +kernel
private theorem hPK_o29 : pluckerUGFast 98 30 30 13 128 18 = (664169, 24812913) := by
  apply pluckerUGFast_of_chunk hMF_o29 hsB_o29 hML_o29 hRL_o29
  rw [show 30 + 128 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o29_0]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o29_1]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o29_2]
  exact hPK_o29_3

private theorem oneBudget14 (h : ℕ) (hl : 1781 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨72,98,30,30,13,18,94⟩ 2 h := by
  have ht := (triStatsFast_eq 98 30 30 13).symm.trans hTS_o28
  have hr := (triRankFastB_eq 72 98 30 30 13).symm.trans hTR_o28
  have hp := (pluckerUGFast_eq 98 30 30 13 128 2 (by decide) (by decide +kernel)).symm.trans hPK_o28
  have hq := (pluckerUGFast_eq 98 30 30 13 128 18 (by decide) (by decide +kernel)).symm.trans hPK_o29
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (98 : ℕ) + 30 = 128 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win15.o30: S=77, D=104, w=32, t=32, u=14, g=2, A=82
private def cML_o30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_o30 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280]
private theorem hMF_o30 : cFastB 32 32 14 136 32 32 = 285 := by decide +kernel
private theorem hsB_o30 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem hML_o30 : buildCMid 32 32 14 136 (nmin (104 + 1) 32) 0 = cML_o30 := by decide +kernel
private theorem hRL_o30 : buildRInf 2 285 200 1 = rIL_o30 := by decide +kernel
private theorem hTS_o30 : triStatsFast 104 32 32 14 = (25365, 1514965, 519685) := by decide +kernel
private theorem hTR_o30_0 : triRankChunk 77 32 32 14 80 25 0 = 422647 := by decide +kernel
private theorem hTR_o30_1 : triRankChunk 77 32 32 14 25 0 422647 = 580029 := by decide +kernel
private theorem hTR_o30 : triRankFastB 77 104 32 32 14 = 580029 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o30_0]
  exact hTR_o30_1
private theorem hPK_o30_0 : pluckerChunk 104 32 32 14 136 2 16 cML_o30 rIL_o30 285 40 128 0 0 = (459377, 3023951) := by decide +kernel
private theorem hPK_o30_1 : pluckerChunk 104 32 32 14 136 2 16 cML_o30 rIL_o30 285 40 88 459377 3023951 = (1145472, 21353553) := by decide +kernel
private theorem hPK_o30_2 : pluckerChunk 104 32 32 14 136 2 16 cML_o30 rIL_o30 285 40 48 1145472 21353553 = (1382993, 36143973) := by decide +kernel
private theorem hPK_o30_3 : pluckerChunk 104 32 32 14 136 2 16 cML_o30 rIL_o30 285 40 8 1382993 36143973 = (1386768, 36491188) := by decide +kernel
private theorem hPK_o30_4 : pluckerChunk 104 32 32 14 136 2 16 cML_o30 rIL_o30 285 8 0 1386768 36491188 = (1386768, 36491188) := by decide +kernel
private theorem hPK_o30 : pluckerUGFast 104 32 32 14 136 2 = (1386768, 36491188) := by
  apply pluckerUGFast_of_chunk hMF_o30 hsB_o30 hML_o30 hRL_o30
  rw [show 32 + 136 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o30_0]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o30_1]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o30_2]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o30_3]
  exact hPK_o30_4

-- Row win15.o31: S=77, D=104, w=32, t=32, u=14, g=20, A=82
private def cML_o31 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_o31 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem hMF_o31 : cFastB 32 32 14 136 32 32 = 285 := by decide +kernel
private theorem hsB_o31 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem hML_o31 : buildCMid 32 32 14 136 (nmin (104 + 1) 32) 0 = cML_o31 := by decide +kernel
private theorem hRL_o31 : buildRInf 20 285 200 1 = rIL_o31 := by decide +kernel
private theorem hTS_o31 : triStatsFast 104 32 32 14 = (25365, 1514965, 519685) := by decide +kernel
private theorem hTR_o31_0 : triRankChunk 77 32 32 14 80 25 0 = 422647 := by decide +kernel
private theorem hTR_o31_1 : triRankChunk 77 32 32 14 25 0 422647 = 580029 := by decide +kernel
private theorem hTR_o31 : triRankFastB 77 104 32 32 14 = 580029 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o31_0]
  exact hTR_o31_1
private theorem hPK_o31_0 : pluckerChunk 104 32 32 14 136 20 16 cML_o31 rIL_o31 285 40 128 0 0 = (358234, 9034536) := by decide +kernel
private theorem hPK_o31_1 : pluckerChunk 104 32 32 14 136 20 16 cML_o31 rIL_o31 285 40 88 358234 9034536 = (779934, 29602136) := by decide +kernel
private theorem hPK_o31_2 : pluckerChunk 104 32 32 14 136 20 16 cML_o31 rIL_o31 285 40 48 779934 29602136 = (824074, 33125757) := by decide +kernel
private theorem hPK_o31_3 : pluckerChunk 104 32 32 14 136 20 16 cML_o31 rIL_o31 285 40 8 824074 33125757 = (824074, 33125757) := by decide +kernel
private theorem hPK_o31_4 : pluckerChunk 104 32 32 14 136 20 16 cML_o31 rIL_o31 285 8 0 824074 33125757 = (824074, 33125757) := by decide +kernel
private theorem hPK_o31 : pluckerUGFast 104 32 32 14 136 20 = (824074, 33125757) := by
  apply pluckerUGFast_of_chunk hMF_o31 hsB_o31 hML_o31 hRL_o31
  rw [show 32 + 136 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o31_0]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o31_1]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o31_2]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o31_3]
  exact hPK_o31_4

private theorem oneBudget15 (h : ℕ) (hl : 1941 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨77,104,32,32,14,20,82⟩ 2 h := by
  have ht := (triStatsFast_eq 104 32 32 14).symm.trans hTS_o30
  have hr := (triRankFastB_eq 77 104 32 32 14).symm.trans hTR_o30
  have hp := (pluckerUGFast_eq 104 32 32 14 136 2 (by decide) (by decide +kernel)).symm.trans hPK_o30
  have hq := (pluckerUGFast_eq 104 32 32 14 136 20 (by decide) (by decide +kernel)).symm.trans hPK_o31
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (104 : ℕ) + 32 = 136 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win16.o32: S=70, D=95, w=29, t=29, u=12, g=1, A=83
private def cML_o32 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_o32 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222]
private theorem hMF_o32 : cFastB 29 29 12 124 29 29 = 234 := by decide +kernel
private theorem hsB_o32 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem hML_o32 : buildCMid 29 29 12 124 (nmin (95 + 1) 29) 0 = cML_o32 := by decide +kernel
private theorem hRL_o32 : buildRInf 1 234 200 1 = rIL_o32 := by decide +kernel
private theorem hTS_o32 : triStatsFast 95 29 29 12 = (19071, 1039350, 351715) := by decide +kernel
private theorem hTR_o32_0 : triRankChunk 70 29 29 12 80 16 0 = 347610 := by decide +kernel
private theorem hTR_o32_1 : triRankChunk 70 29 29 12 16 0 347610 = 394995 := by decide +kernel
private theorem hTR_o32 : triRankFastB 70 95 29 29 12 = 394995 := by
  apply triRankFastB_of_chunk
  rw [show 95 + 1 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o32_0]
  exact hTR_o32_1
private theorem hPK_o32_0 : pluckerChunk 95 29 29 12 124 1 15 cML_o32 rIL_o32 234 40 113 0 0 = (381548, 2274813) := by decide +kernel
private theorem hPK_o32_1 : pluckerChunk 95 29 29 12 124 1 15 cML_o32 rIL_o32 234 40 73 381548 2274813 = (864693, 15482443) := by decide +kernel
private theorem hPK_o32_2 : pluckerChunk 95 29 29 12 124 1 15 cML_o32 rIL_o32 234 40 33 864693 15482443 = (988504, 23040395) := by decide +kernel
private theorem hPK_o32_3 : pluckerChunk 95 29 29 12 124 1 15 cML_o32 rIL_o32 234 33 0 988504 23040395 = (988516, 23041514) := by decide +kernel
private theorem hPK_o32 : pluckerUGFast 95 29 29 12 124 1 = (988516, 23041514) := by
  apply pluckerUGFast_of_chunk hMF_o32 hsB_o32 hML_o32 hRL_o32
  rw [show 29 + 124 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o32_0]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o32_1]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o32_2]
  exact hPK_o32_3

-- Row win16.o33: S=70, D=95, w=29, t=29, u=12, g=20, A=83
private def cML_o33 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_o33 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217]
private theorem hMF_o33 : cFastB 29 29 12 124 29 29 = 234 := by decide +kernel
private theorem hsB_o33 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem hML_o33 : buildCMid 29 29 12 124 (nmin (95 + 1) 29) 0 = cML_o33 := by decide +kernel
private theorem hRL_o33 : buildRInf 20 234 200 1 = rIL_o33 := by decide +kernel
private theorem hTS_o33 : triStatsFast 95 29 29 12 = (19071, 1039350, 351715) := by decide +kernel
private theorem hTR_o33_0 : triRankChunk 70 29 29 12 80 16 0 = 347610 := by decide +kernel
private theorem hTR_o33_1 : triRankChunk 70 29 29 12 16 0 347610 = 394995 := by decide +kernel
private theorem hTR_o33 : triRankFastB 70 95 29 29 12 = 394995 := by
  apply triRankFastB_of_chunk
  rw [show 95 + 1 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o33_0]
  exact hTR_o33_1
private theorem hPK_o33_0 : pluckerChunk 95 29 29 12 124 20 15 cML_o33 rIL_o33 234 40 113 0 0 = (281600, 7337887) := by decide +kernel
private theorem hPK_o33_1 : pluckerChunk 95 29 29 12 124 20 15 cML_o33 rIL_o33 234 40 73 281600 7337887 = (532199, 19915210) := by decide +kernel
private theorem hPK_o33_2 : pluckerChunk 95 29 29 12 124 20 15 cML_o33 rIL_o33 234 40 33 532199 19915210 = (539540, 20505274) := by decide +kernel
private theorem hPK_o33_3 : pluckerChunk 95 29 29 12 124 20 15 cML_o33 rIL_o33 234 33 0 539540 20505274 = (539540, 20505274) := by decide +kernel
private theorem hPK_o33 : pluckerUGFast 95 29 29 12 124 20 = (539540, 20505274) := by
  apply pluckerUGFast_of_chunk hMF_o33 hsB_o33 hML_o33 hRL_o33
  rw [show 29 + 124 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o33_0]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o33_1]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o33_2]
  exact hPK_o33_3

private theorem oneBudget16 (h : ℕ) (hl : 2111 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨70,95,29,29,12,20,83⟩ 1 h := by
  have ht := (triStatsFast_eq 95 29 29 12).symm.trans hTS_o32
  have hr := (triRankFastB_eq 70 95 29 29 12).symm.trans hTR_o32
  have hp := (pluckerUGFast_eq 95 29 29 12 124 1 (by decide) (by decide +kernel)).symm.trans hPK_o32
  have hq := (pluckerUGFast_eq 95 29 29 12 124 20 (by decide) (by decide +kernel)).symm.trans hPK_o33
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (95 : ℕ) + 29 = 124 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win17.o34: S=61, D=83, w=26, t=26, u=12, g=1, A=83
private def cML_o34 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192, 194]
private def rIL_o34 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193]
private theorem hMF_o34 : cFastB 26 26 12 109 26 26 = 195 := by decide +kernel
private theorem hsB_o34 : Nat.sqrt 195 = 13 := by decide +kernel
private theorem hML_o34 : buildCMid 26 26 12 109 (nmin (83 + 1) 26) 0 = cML_o34 := by decide +kernel
private theorem hRL_o34 : buildRInf 1 195 200 1 = rIL_o34 := by decide +kernel
private theorem hTS_o34 : triStatsFast 83 26 26 12 = (13845, 661375, 230841) := by decide +kernel
private theorem hTR_o34_0 : triRankChunk 61 26 26 12 80 4 0 = 247154 := by decide +kernel
private theorem hTR_o34_1 : triRankChunk 61 26 26 12 4 0 247154 = 248329 := by decide +kernel
private theorem hTR_o34 : triRankFastB 61 83 26 26 12 = 248329 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o34_0]
  exact hTR_o34_1
private theorem hPK_o34_0 : pluckerChunk 83 26 26 12 109 1 13 cML_o34 rIL_o34 195 40 95 0 0 = (293385, 1902833) := by decide +kernel
private theorem hPK_o34_1 : pluckerChunk 83 26 26 12 109 1 13 cML_o34 rIL_o34 195 40 55 293385 1902833 = (589751, 10624329) := by decide +kernel
private theorem hPK_o34_2 : pluckerChunk 83 26 26 12 109 1 13 cML_o34 rIL_o34 195 40 15 589751 10624329 = (625356, 12757499) := by decide +kernel
private theorem hPK_o34_3 : pluckerChunk 83 26 26 12 109 1 13 cML_o34 rIL_o34 195 15 0 625356 12757499 = (625356, 12757499) := by decide +kernel
private theorem hPK_o34 : pluckerUGFast 83 26 26 12 109 1 = (625356, 12757499) := by
  apply pluckerUGFast_of_chunk hMF_o34 hsB_o34 hML_o34 hRL_o34
  rw [show 26 + 109 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o34_0]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o34_1]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o34_2]
  exact hPK_o34_3

-- Row win17.o35: S=61, D=83, w=26, t=26, u=12, g=16, A=83
private def cML_o35 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192, 194]
private def rIL_o35 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192]
private theorem hMF_o35 : cFastB 26 26 12 109 26 26 = 195 := by decide +kernel
private theorem hsB_o35 : Nat.sqrt 195 = 13 := by decide +kernel
private theorem hML_o35 : buildCMid 26 26 12 109 (nmin (83 + 1) 26) 0 = cML_o35 := by decide +kernel
private theorem hRL_o35 : buildRInf 16 195 200 1 = rIL_o35 := by decide +kernel
private theorem hTS_o35 : triStatsFast 83 26 26 12 = (13845, 661375, 230841) := by decide +kernel
private theorem hTR_o35_0 : triRankChunk 61 26 26 12 80 4 0 = 247154 := by decide +kernel
private theorem hTR_o35_1 : triRankChunk 61 26 26 12 4 0 247154 = 248329 := by decide +kernel
private theorem hTR_o35 : triRankFastB 61 83 26 26 12 = 248329 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o35_0]
  exact hTR_o35_1
private theorem hPK_o35_0 : pluckerChunk 83 26 26 12 109 16 13 cML_o35 rIL_o35 195 40 95 0 0 = (218761, 5008839) := by decide +kernel
private theorem hPK_o35_1 : pluckerChunk 83 26 26 12 109 16 13 cML_o35 rIL_o35 195 40 55 218761 5008839 = (358886, 11528814) := by decide +kernel
private theorem hPK_o35_2 : pluckerChunk 83 26 26 12 109 16 13 cML_o35 rIL_o35 195 40 15 358886 11528814 = (358995, 11537407) := by decide +kernel
private theorem hPK_o35_3 : pluckerChunk 83 26 26 12 109 16 13 cML_o35 rIL_o35 195 15 0 358995 11537407 = (358995, 11537407) := by decide +kernel
private theorem hPK_o35 : pluckerUGFast 83 26 26 12 109 16 = (358995, 11537407) := by
  apply pluckerUGFast_of_chunk hMF_o35 hsB_o35 hML_o35 hRL_o35
  rw [show 26 + 109 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o35_0]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o35_1]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o35_2]
  exact hPK_o35_3

private theorem oneBudget17 (h : ℕ) (hl : 2281 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨61,83,26,26,12,16,83⟩ 1 h := by
  have ht := (triStatsFast_eq 83 26 26 12).symm.trans hTS_o34
  have hr := (triRankFastB_eq 61 83 26 26 12).symm.trans hTR_o34
  have hp := (pluckerUGFast_eq 83 26 26 12 109 1 (by decide) (by decide +kernel)).symm.trans hPK_o34
  have hq := (pluckerUGFast_eq 83 26 26 12 109 16 (by decide) (by decide +kernel)).symm.trans hPK_o35
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (83 : ℕ) + 26 = 109 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win18.o36: S=61, D=83, w=25, t=25, u=11, g=1, A=83
private def cML_o36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_o36 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179]
private theorem hMF_o36 : cFastB 25 25 11 108 25 25 = 180 := by decide +kernel
private theorem hsB_o36 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem hML_o36 : buildCMid 25 25 11 108 (nmin (83 + 1) 25) 0 = cML_o36 := by decide +kernel
private theorem hRL_o36 : buildRInf 1 180 200 1 = rIL_o36 := by decide +kernel
private theorem hTS_o36 : triStatsFast 83 25 25 11 = (12870, 611790, 205706) := by decide +kernel
private theorem hTR_o36_0 : triRankChunk 61 25 25 11 80 4 0 = 231225 := by decide +kernel
private theorem hTR_o36_1 : triRankChunk 61 25 25 11 4 0 231225 = 232400 := by decide +kernel
private theorem hTR_o36 : triRankFastB 61 83 25 25 11 = 232400 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o36_0]
  exact hTR_o36_1
private theorem hPK_o36_0 : pluckerChunk 83 25 25 11 108 1 13 cML_o36 rIL_o36 180 40 93 0 0 = (279568, 1891287) := by decide +kernel
private theorem hPK_o36_1 : pluckerChunk 83 25 25 11 108 1 13 cML_o36 rIL_o36 180 40 53 279568 1891287 = (548102, 10097132) := by decide +kernel
private theorem hPK_o36_2 : pluckerChunk 83 25 25 11 108 1 13 cML_o36 rIL_o36 180 40 13 548102 10097132 = (578388, 11940907) := by decide +kernel
private theorem hPK_o36_3 : pluckerChunk 83 25 25 11 108 1 13 cML_o36 rIL_o36 180 13 0 578388 11940907 = (578388, 11940907) := by decide +kernel
private theorem hPK_o36 : pluckerUGFast 83 25 25 11 108 1 = (578388, 11940907) := by
  apply pluckerUGFast_of_chunk hMF_o36 hsB_o36 hML_o36 hRL_o36
  rw [show 25 + 108 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o36_0]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o36_1]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o36_2]
  exact hPK_o36_3

-- Row win18.o37: S=61, D=83, w=25, t=25, u=11, g=16, A=83
private def cML_o37 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_o37 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem hMF_o37 : cFastB 25 25 11 108 25 25 = 180 := by decide +kernel
private theorem hsB_o37 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem hML_o37 : buildCMid 25 25 11 108 (nmin (83 + 1) 25) 0 = cML_o37 := by decide +kernel
private theorem hRL_o37 : buildRInf 16 180 200 1 = rIL_o37 := by decide +kernel
private theorem hTS_o37 : triStatsFast 83 25 25 11 = (12870, 611790, 205706) := by decide +kernel
private theorem hTR_o37_0 : triRankChunk 61 25 25 11 80 4 0 = 231225 := by decide +kernel
private theorem hTR_o37_1 : triRankChunk 61 25 25 11 4 0 231225 = 232400 := by decide +kernel
private theorem hTR_o37 : triRankFastB 61 83 25 25 11 = 232400 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o37_0]
  exact hTR_o37_1
private theorem hPK_o37_0 : pluckerChunk 83 25 25 11 108 16 13 cML_o37 rIL_o37 180 40 93 0 0 = (208119, 4835620) := by decide +kernel
private theorem hPK_o37_1 : pluckerChunk 83 25 25 11 108 16 13 cML_o37 rIL_o37 180 40 53 208119 4835620 = (334624, 10816629) := by decide +kernel
private theorem hPK_o37_2 : pluckerChunk 83 25 25 11 108 16 13 cML_o37 rIL_o37 180 40 13 334624 10816629 = (334679, 10821015) := by decide +kernel
private theorem hPK_o37_3 : pluckerChunk 83 25 25 11 108 16 13 cML_o37 rIL_o37 180 13 0 334679 10821015 = (334679, 10821015) := by decide +kernel
private theorem hPK_o37 : pluckerUGFast 83 25 25 11 108 16 = (334679, 10821015) := by
  apply pluckerUGFast_of_chunk hMF_o37 hsB_o37 hML_o37 hRL_o37
  rw [show 25 + 108 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o37_0]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o37_1]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o37_2]
  exact hPK_o37_3

private theorem oneBudget18 (h : ℕ) (hl : 2366 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨61,83,25,25,11,16,83⟩ 1 h := by
  have ht := (triStatsFast_eq 83 25 25 11).symm.trans hTS_o36
  have hr := (triRankFastB_eq 61 83 25 25 11).symm.trans hTR_o36
  have hp := (pluckerUGFast_eq 83 25 25 11 108 1 (by decide) (by decide +kernel)).symm.trans hPK_o36
  have hq := (pluckerUGFast_eq 83 25 25 11 108 16 (by decide) (by decide +kernel)).symm.trans hPK_o37
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (83 : ℕ) + 25 = 108 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win19.o38: S=61, D=83, w=25, t=25, u=11, g=2, A=101
private def cML_o38 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_o38 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem hMF_o38 : cFastB 25 25 11 108 25 25 = 180 := by decide +kernel
private theorem hsB_o38 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem hML_o38 : buildCMid 25 25 11 108 (nmin (83 + 1) 25) 0 = cML_o38 := by decide +kernel
private theorem hRL_o38 : buildRInf 2 180 200 1 = rIL_o38 := by decide +kernel
private theorem hTS_o38 : triStatsFast 83 25 25 11 = (12870, 611790, 205706) := by decide +kernel
private theorem hTR_o38_0 : triRankChunk 61 25 25 11 80 4 0 = 231225 := by decide +kernel
private theorem hTR_o38_1 : triRankChunk 61 25 25 11 4 0 231225 = 232400 := by decide +kernel
private theorem hTR_o38 : triRankFastB 61 83 25 25 11 = 232400 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o38_0]
  exact hTR_o38_1
private theorem hPK_o38_0 : pluckerChunk 83 25 25 11 108 2 13 cML_o38 rIL_o38 180 40 93 0 0 = (273781, 2210875) := by decide +kernel
private theorem hPK_o38_1 : pluckerChunk 83 25 25 11 108 2 13 cML_o38 rIL_o38 180 40 53 273781 2210875 = (526190, 10441114) := by decide +kernel
private theorem hPK_o38_2 : pluckerChunk 83 25 25 11 108 2 13 cML_o38 rIL_o38 180 40 13 526190 10441114 = (549589, 11905194) := by decide +kernel
private theorem hPK_o38_3 : pluckerChunk 83 25 25 11 108 2 13 cML_o38 rIL_o38 180 13 0 549589 11905194 = (549589, 11905194) := by decide +kernel
private theorem hPK_o38 : pluckerUGFast 83 25 25 11 108 2 = (549589, 11905194) := by
  apply pluckerUGFast_of_chunk hMF_o38 hsB_o38 hML_o38 hRL_o38
  rw [show 25 + 108 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o38_0]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o38_1]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o38_2]
  exact hPK_o38_3

-- Row win19.o39: S=61, D=83, w=25, t=25, u=11, g=16, A=101
private def cML_o39 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_o39 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem hMF_o39 : cFastB 25 25 11 108 25 25 = 180 := by decide +kernel
private theorem hsB_o39 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem hML_o39 : buildCMid 25 25 11 108 (nmin (83 + 1) 25) 0 = cML_o39 := by decide +kernel
private theorem hRL_o39 : buildRInf 16 180 200 1 = rIL_o39 := by decide +kernel
private theorem hTS_o39 : triStatsFast 83 25 25 11 = (12870, 611790, 205706) := by decide +kernel
private theorem hTR_o39_0 : triRankChunk 61 25 25 11 80 4 0 = 231225 := by decide +kernel
private theorem hTR_o39_1 : triRankChunk 61 25 25 11 4 0 231225 = 232400 := by decide +kernel
private theorem hTR_o39 : triRankFastB 61 83 25 25 11 = 232400 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o39_0]
  exact hTR_o39_1
private theorem hPK_o39_0 : pluckerChunk 83 25 25 11 108 16 13 cML_o39 rIL_o39 180 40 93 0 0 = (208119, 4835620) := by decide +kernel
private theorem hPK_o39_1 : pluckerChunk 83 25 25 11 108 16 13 cML_o39 rIL_o39 180 40 53 208119 4835620 = (334624, 10816629) := by decide +kernel
private theorem hPK_o39_2 : pluckerChunk 83 25 25 11 108 16 13 cML_o39 rIL_o39 180 40 13 334624 10816629 = (334679, 10821015) := by decide +kernel
private theorem hPK_o39_3 : pluckerChunk 83 25 25 11 108 16 13 cML_o39 rIL_o39 180 13 0 334679 10821015 = (334679, 10821015) := by decide +kernel
private theorem hPK_o39 : pluckerUGFast 83 25 25 11 108 16 = (334679, 10821015) := by
  apply pluckerUGFast_of_chunk hMF_o39 hsB_o39 hML_o39 hRL_o39
  rw [show 25 + 108 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o39_0]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o39_1]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o39_2]
  exact hPK_o39_3

private theorem oneBudget19 (h : ℕ) (hl : 2451 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨61,83,25,25,11,16,101⟩ 2 h := by
  have ht := (triStatsFast_eq 83 25 25 11).symm.trans hTS_o38
  have hr := (triRankFastB_eq 61 83 25 25 11).symm.trans hTR_o38
  have hp := (pluckerUGFast_eq 83 25 25 11 108 2 (by decide) (by decide +kernel)).symm.trans hPK_o38
  have hq := (pluckerUGFast_eq 83 25 25 11 108 16 (by decide) (by decide +kernel)).symm.trans hPK_o39
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (83 : ℕ) + 25 = 108 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win20.o40: S=57, D=77, w=23, t=23, u=11, g=1, A=101
private def cML_o40 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 101, 111, 120, 128, 135, 141, 146, 150, 153, 155]
private def rIL_o40 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153]
private theorem hMF_o40 : cFastB 23 23 11 100 23 23 = 156 := by decide +kernel
private theorem hsB_o40 : Nat.sqrt 156 = 12 := by decide +kernel
private theorem hML_o40 : buildCMid 23 23 11 100 (nmin (77 + 1) 23) 0 = cML_o40 := by decide +kernel
private theorem hRL_o40 : buildRInf 1 156 200 1 = rIL_o40 := by decide +kernel
private theorem hTS_o40 : triStatsFast 77 23 23 11 = (10374, 457028, 153296) := by decide +kernel
private theorem hTR_o40_0 : triRankChunk 57 23 23 11 78 0 0 = 177134 := by decide +kernel
private theorem hTR_o40 : triRankFastB 57 77 23 23 11 = 177134 := by
  apply triRankFastB_of_chunk
  exact hTR_o40_0
private theorem hPK_o40_0 : pluckerChunk 77 23 23 11 100 1 12 cML_o40 rIL_o40 156 40 83 0 0 = (232219, 1692388) := by decide +kernel
private theorem hPK_o40_1 : pluckerChunk 77 23 23 11 100 1 12 cML_o40 rIL_o40 156 40 43 232219 1692388 = (420103, 7680343) := by decide +kernel
private theorem hPK_o40_2 : pluckerChunk 77 23 23 11 100 1 12 cML_o40 rIL_o40 156 40 3 420103 7680343 = (430528, 8315117) := by decide +kernel
private theorem hPK_o40_3 : pluckerChunk 77 23 23 11 100 1 12 cML_o40 rIL_o40 156 3 0 430528 8315117 = (430528, 8315117) := by decide +kernel
private theorem hPK_o40 : pluckerUGFast 77 23 23 11 100 1 = (430528, 8315117) := by
  apply pluckerUGFast_of_chunk hMF_o40 hsB_o40 hML_o40 hRL_o40
  rw [show 23 + 100 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o40_0]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o40_1]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o40_2]
  exact hPK_o40_3

-- Row win20.o41: S=57, D=77, w=23, t=23, u=11, g=16, A=101
private def cML_o41 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 101, 111, 120, 128, 135, 141, 146, 150, 153, 155]
private def rIL_o41 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem hMF_o41 : cFastB 23 23 11 100 23 23 = 156 := by decide +kernel
private theorem hsB_o41 : Nat.sqrt 156 = 12 := by decide +kernel
private theorem hML_o41 : buildCMid 23 23 11 100 (nmin (77 + 1) 23) 0 = cML_o41 := by decide +kernel
private theorem hRL_o41 : buildRInf 16 156 200 1 = rIL_o41 := by decide +kernel
private theorem hTS_o41 : triStatsFast 77 23 23 11 = (10374, 457028, 153296) := by decide +kernel
private theorem hTR_o41_0 : triRankChunk 57 23 23 11 78 0 0 = 177134 := by decide +kernel
private theorem hTR_o41 : triRankFastB 57 77 23 23 11 = 177134 := by
  apply triRankFastB_of_chunk
  exact hTR_o41_0
private theorem hPK_o41_0 : pluckerChunk 77 23 23 11 100 16 12 cML_o41 rIL_o41 156 40 83 0 0 = (166354, 3960407) := by decide +kernel
private theorem hPK_o41_1 : pluckerChunk 77 23 23 11 100 16 12 cML_o41 rIL_o41 156 40 43 166354 3960407 = (240330, 7421229) := by decide +kernel
private theorem hPK_o41_2 : pluckerChunk 77 23 23 11 100 16 12 cML_o41 rIL_o41 156 40 3 240330 7421229 = (240330, 7421229) := by decide +kernel
private theorem hPK_o41_3 : pluckerChunk 77 23 23 11 100 16 12 cML_o41 rIL_o41 156 3 0 240330 7421229 = (240330, 7421229) := by decide +kernel
private theorem hPK_o41 : pluckerUGFast 77 23 23 11 100 16 = (240330, 7421229) := by
  apply pluckerUGFast_of_chunk hMF_o41 hsB_o41 hML_o41 hRL_o41
  rw [show 23 + 100 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o41_0]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o41_1]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o41_2]
  exact hPK_o41_3

private theorem oneBudget20 (h : ℕ) (hl : 2551 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨57,77,23,23,11,16,101⟩ 1 h := by
  have ht := (triStatsFast_eq 77 23 23 11).symm.trans hTS_o40
  have hr := (triRankFastB_eq 57 77 23 23 11).symm.trans hTR_o40
  have hp := (pluckerUGFast_eq 77 23 23 11 100 1 (by decide) (by decide +kernel)).symm.trans hPK_o40
  have hq := (pluckerUGFast_eq 77 23 23 11 100 16 (by decide) (by decide +kernel)).symm.trans hPK_o41
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (77 : ℕ) + 23 = 100 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win21.o42: S=57, D=77, w=23, t=23, u=10, g=1, A=92
private def cML_o42 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_o42 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153]
private theorem hMF_o42 : cFastB 23 23 10 100 23 23 = 154 := by decide +kernel
private theorem hsB_o42 : Nat.sqrt 154 = 12 := by decide +kernel
private theorem hML_o42 : buildCMid 23 23 10 100 (nmin (77 + 1) 23) 0 = cML_o42 := by decide +kernel
private theorem hRL_o42 : buildRInf 1 154 200 1 = rIL_o42 := by decide +kernel
private theorem hTS_o42 : triStatsFast 77 23 23 10 = (10241, 451143, 150304) := by decide +kernel
private theorem hTR_o42_0 : triRankChunk 57 23 23 10 78 0 0 = 174885 := by decide +kernel
private theorem hTR_o42 : triRankFastB 57 77 23 23 10 = 174885 := by
  apply triRankFastB_of_chunk
  exact hTR_o42_0
private theorem hPK_o42_0 : pluckerChunk 77 23 23 10 100 1 12 cML_o42 rIL_o42 154 40 83 0 0 = (229974, 1686450) := by decide +kernel
private theorem hPK_o42_1 : pluckerChunk 77 23 23 10 100 1 12 cML_o42 rIL_o42 154 40 43 229974 1686450 = (414781, 7596136) := by decide +kernel
private theorem hPK_o42_2 : pluckerChunk 77 23 23 10 100 1 12 cML_o42 rIL_o42 154 40 3 414781 7596136 = (424864, 8211345) := by decide +kernel
private theorem hPK_o42_3 : pluckerChunk 77 23 23 10 100 1 12 cML_o42 rIL_o42 154 3 0 424864 8211345 = (424864, 8211345) := by decide +kernel
private theorem hPK_o42 : pluckerUGFast 77 23 23 10 100 1 = (424864, 8211345) := by
  apply pluckerUGFast_of_chunk hMF_o42 hsB_o42 hML_o42 hRL_o42
  rw [show 23 + 100 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o42_0]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o42_1]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o42_2]
  exact hPK_o42_3

-- Row win21.o43: S=57, D=77, w=23, t=23, u=10, g=16, A=92
private def cML_o43 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_o43 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem hMF_o43 : cFastB 23 23 10 100 23 23 = 154 := by decide +kernel
private theorem hsB_o43 : Nat.sqrt 154 = 12 := by decide +kernel
private theorem hML_o43 : buildCMid 23 23 10 100 (nmin (77 + 1) 23) 0 = cML_o43 := by decide +kernel
private theorem hRL_o43 : buildRInf 16 154 200 1 = rIL_o43 := by decide +kernel
private theorem hTS_o43 : triStatsFast 77 23 23 10 = (10241, 451143, 150304) := by decide +kernel
private theorem hTR_o43_0 : triRankChunk 57 23 23 10 78 0 0 = 174885 := by decide +kernel
private theorem hTR_o43 : triRankFastB 57 77 23 23 10 = 174885 := by
  apply triRankFastB_of_chunk
  exact hTR_o43_0
private theorem hPK_o43_0 : pluckerChunk 77 23 23 10 100 16 12 cML_o43 rIL_o43 154 40 83 0 0 = (164801, 3926515) := by decide +kernel
private theorem hPK_o43_1 : pluckerChunk 77 23 23 10 100 16 12 cML_o43 rIL_o43 154 40 43 164801 3926515 = (237517, 7332424) := by decide +kernel
private theorem hPK_o43_2 : pluckerChunk 77 23 23 10 100 16 12 cML_o43 rIL_o43 154 40 3 237517 7332424 = (237517, 7332424) := by decide +kernel
private theorem hPK_o43_3 : pluckerChunk 77 23 23 10 100 16 12 cML_o43 rIL_o43 154 3 0 237517 7332424 = (237517, 7332424) := by decide +kernel
private theorem hPK_o43 : pluckerUGFast 77 23 23 10 100 16 = (237517, 7332424) := by
  apply pluckerUGFast_of_chunk hMF_o43 hsB_o43 hML_o43 hRL_o43
  rw [show 23 + 100 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o43_0]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o43_1]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o43_2]
  exact hPK_o43_3

private theorem oneBudget21 (h : ℕ) (hl : 2701 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨57,77,23,23,10,16,92⟩ 1 h := by
  have ht := (triStatsFast_eq 77 23 23 10).symm.trans hTS_o42
  have hr := (triRankFastB_eq 57 77 23 23 10).symm.trans hTR_o42
  have hp := (pluckerUGFast_eq 77 23 23 10 100 1 (by decide) (by decide +kernel)).symm.trans hPK_o42
  have hq := (pluckerUGFast_eq 77 23 23 10 100 16 (by decide) (by decide +kernel)).symm.trans hPK_o43
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (77 : ℕ) + 23 = 100 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win22.o44: S=50, D=68, w=21, t=21, u=10, g=1, A=85
private def cML_o44 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 87, 96, 104, 111, 117, 122, 126, 129, 131]
private def rIL_o44 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem hMF_o44 : cFastB 21 21 10 89 21 21 = 132 := by decide +kernel
private theorem hsB_o44 : Nat.sqrt 132 = 11 := by decide +kernel
private theorem hML_o44 : buildCMid 21 21 10 89 (nmin (68 + 1) 21) 0 = cML_o44 := by decide +kernel
private theorem hRL_o44 : buildRInf 1 132 200 1 = rIL_o44 := by decide +kernel
private theorem hTS_o44 : triStatsFast 68 21 21 10 = (7722, 301642, 103928) := by decide +kernel
private theorem hTR_o44_0 : triRankChunk 50 21 21 10 69 0 0 = 114242 := by decide +kernel
private theorem hTR_o44 : triRankFastB 50 68 21 21 10 = 114242 := by
  apply triRankFastB_of_chunk
  exact hTR_o44_0
private theorem hPK_o44_0 : pluckerChunk 68 21 21 10 89 1 11 cML_o44 rIL_o44 132 40 70 0 0 = (175846, 1390132) := by decide +kernel
private theorem hPK_o44_1 : pluckerChunk 68 21 21 10 89 1 11 cML_o44 rIL_o44 132 40 30 175846 1390132 = (281516, 4781531) := by decide +kernel
private theorem hPK_o44_2 : pluckerChunk 68 21 21 10 89 1 11 cML_o44 rIL_o44 132 30 0 281516 4781531 = (282192, 4822653) := by decide +kernel
private theorem hPK_o44 : pluckerUGFast 68 21 21 10 89 1 = (282192, 4822653) := by
  apply pluckerUGFast_of_chunk hMF_o44 hsB_o44 hML_o44 hRL_o44
  rw [show 21 + 89 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o44_0]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o44_1]
  exact hPK_o44_2

-- Row win22.o45: S=50, D=68, w=21, t=21, u=10, g=12, A=85
private def cML_o45 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 87, 96, 104, 111, 117, 122, 126, 129, 131]
private def rIL_o45 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127]
private theorem hMF_o45 : cFastB 21 21 10 89 21 21 = 132 := by decide +kernel
private theorem hsB_o45 : Nat.sqrt 132 = 11 := by decide +kernel
private theorem hML_o45 : buildCMid 21 21 10 89 (nmin (68 + 1) 21) 0 = cML_o45 := by decide +kernel
private theorem hRL_o45 : buildRInf 12 132 200 1 = rIL_o45 := by decide +kernel
private theorem hTS_o45 : triStatsFast 68 21 21 10 = (7722, 301642, 103928) := by decide +kernel
private theorem hTR_o45_0 : triRankChunk 50 21 21 10 69 0 0 = 114242 := by decide +kernel
private theorem hTR_o45 : triRankFastB 50 68 21 21 10 = 114242 := by
  apply triRankFastB_of_chunk
  exact hTR_o45_0
private theorem hPK_o45_0 : pluckerChunk 68 21 21 10 89 12 11 cML_o45 rIL_o45 132 40 70 0 0 = (130734, 2664239) := by decide +kernel
private theorem hPK_o45_1 : pluckerChunk 68 21 21 10 89 12 11 cML_o45 rIL_o45 132 40 30 130734 2664239 = (172075, 4427825) := by decide +kernel
private theorem hPK_o45_2 : pluckerChunk 68 21 21 10 89 12 11 cML_o45 rIL_o45 132 30 0 172075 4427825 = (172075, 4427825) := by decide +kernel
private theorem hPK_o45 : pluckerUGFast 68 21 21 10 89 12 = (172075, 4427825) := by
  apply pluckerUGFast_of_chunk hMF_o45 hsB_o45 hML_o45 hRL_o45
  rw [show 21 + 89 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o45_0]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o45_1]
  exact hPK_o45_2

private theorem oneBudget22 (h : ℕ) (hl : 2831 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨50,68,21,21,10,12,85⟩ 1 h := by
  have ht := (triStatsFast_eq 68 21 21 10).symm.trans hTS_o44
  have hr := (triRankFastB_eq 50 68 21 21 10).symm.trans hTR_o44
  have hp := (pluckerUGFast_eq 68 21 21 10 89 1 (by decide) (by decide +kernel)).symm.trans hPK_o44
  have hq := (pluckerUGFast_eq 68 21 21 10 89 12 (by decide) (by decide +kernel)).symm.trans hPK_o45
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (68 : ℕ) + 21 = 89 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win23.o46: S=50, D=68, w=20, t=20, u=8, g=1, A=87
private def cML_o46 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_o46 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem hMF_o46 : cFastB 20 20 8 88 20 20 = 117 := by decide +kernel
private theorem hsB_o46 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem hML_o46 : buildCMid 20 20 8 88 (nmin (68 + 1) 20) 0 = cML_o46 := by decide +kernel
private theorem hRL_o46 : buildRInf 1 117 200 1 = rIL_o46 := by decide +kernel
private theorem hTS_o46 : triStatsFast 68 20 20 8 = (6903, 268008, 87144) := by decide +kernel
private theorem hTR_o46_0 : triRankChunk 50 20 20 8 69 0 0 = 103004 := by decide +kernel
private theorem hTR_o46 : triRankFastB 50 68 20 20 8 = 103004 := by
  apply triRankFastB_of_chunk
  exact hTR_o46_0
private theorem hPK_o46_0 : pluckerChunk 68 20 20 8 88 1 10 cML_o46 rIL_o46 117 40 68 0 0 = (160511, 1345879) := by decide +kernel
private theorem hPK_o46_1 : pluckerChunk 68 20 20 8 88 1 10 cML_o46 rIL_o46 117 40 28 160511 1345879 = (250201, 4328158) := by decide +kernel
private theorem hPK_o46_2 : pluckerChunk 68 20 20 8 88 1 10 cML_o46 rIL_o46 117 28 0 250201 4328158 = (250547, 4349674) := by decide +kernel
private theorem hPK_o46 : pluckerUGFast 68 20 20 8 88 1 = (250547, 4349674) := by
  apply pluckerUGFast_of_chunk hMF_o46 hsB_o46 hML_o46 hRL_o46
  rw [show 20 + 88 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o46_0]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o46_1]
  exact hPK_o46_2

-- Row win23.o47: S=50, D=68, w=20, t=20, u=8, g=12, A=87
private def cML_o47 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_o47 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem hMF_o47 : cFastB 20 20 8 88 20 20 = 117 := by decide +kernel
private theorem hsB_o47 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem hML_o47 : buildCMid 20 20 8 88 (nmin (68 + 1) 20) 0 = cML_o47 := by decide +kernel
private theorem hRL_o47 : buildRInf 12 117 200 1 = rIL_o47 := by decide +kernel
private theorem hTS_o47 : triStatsFast 68 20 20 8 = (6903, 268008, 87144) := by decide +kernel
private theorem hTR_o47_0 : triRankChunk 50 20 20 8 69 0 0 = 103004 := by decide +kernel
private theorem hTR_o47 : triRankFastB 50 68 20 20 8 = 103004 := by
  apply triRankFastB_of_chunk
  exact hTR_o47_0
private theorem hPK_o47_0 : pluckerChunk 68 20 20 8 88 12 10 cML_o47 rIL_o47 117 40 68 0 0 = (119447, 2480025) := by decide +kernel
private theorem hPK_o47_1 : pluckerChunk 68 20 20 8 88 12 10 cML_o47 rIL_o47 117 40 28 119447 2480025 = (154553, 4006471) := by decide +kernel
private theorem hPK_o47_2 : pluckerChunk 68 20 20 8 88 12 10 cML_o47 rIL_o47 117 28 0 154553 4006471 = (154553, 4006471) := by decide +kernel
private theorem hPK_o47 : pluckerUGFast 68 20 20 8 88 12 = (154553, 4006471) := by
  apply pluckerUGFast_of_chunk hMF_o47 hsB_o47 hML_o47 hRL_o47
  rw [show 20 + 88 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o47_0]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o47_1]
  exact hPK_o47_2

private theorem oneBudget23 (h : ℕ) (hl : 2961 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨50,68,20,20,8,12,87⟩ 1 h := by
  have ht := (triStatsFast_eq 68 20 20 8).symm.trans hTS_o46
  have hr := (triRankFastB_eq 50 68 20 20 8).symm.trans hTR_o46
  have hp := (pluckerUGFast_eq 68 20 20 8 88 1 (by decide) (by decide +kernel)).symm.trans hPK_o46
  have hq := (pluckerUGFast_eq 68 20 20 8 88 12 (by decide) (by decide +kernel)).symm.trans hPK_o47
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (68 : ℕ) + 20 = 88 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win24.o48: S=48, D=65, w=19, t=19, u=9, g=1, A=95
private def cML_o48 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 74, 82, 89, 95, 100, 104, 107, 109]
private def rIL_o48 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem hMF_o48 : cFastB 19 19 9 84 19 19 = 110 := by decide +kernel
private theorem hsB_o48 : Nat.sqrt 110 = 10 := by decide +kernel
private theorem hML_o48 : buildCMid 19 19 9 84 (nmin (65 + 1) 19) 0 = cML_o48 := by decide +kernel
private theorem hRL_o48 : buildRInf 1 110 200 1 = rIL_o48 := by decide +kernel
private theorem hTS_o48 : triStatsFast 65 19 19 9 = (6215, 230505, 75680) := by decide +kernel
private theorem hTR_o48_0 : triRankChunk 48 19 19 9 66 0 0 = 89649 := by decide +kernel
private theorem hTR_o48 : triRankFastB 48 65 19 19 9 = 89649 := by
  apply triRankFastB_of_chunk
  exact hTR_o48_0
private theorem hPK_o48_0 : pluckerChunk 65 19 19 9 84 1 10 cML_o48 rIL_o48 110 40 63 0 0 = (144533, 1248508) := by decide +kernel
private theorem hPK_o48_1 : pluckerChunk 65 19 19 9 84 1 10 cML_o48 rIL_o48 110 40 23 144533 1248508 = (215089, 3584563) := by decide +kernel
private theorem hPK_o48_2 : pluckerChunk 65 19 19 9 84 1 10 cML_o48 rIL_o48 110 23 0 215089 3584563 = (215108, 3585760) := by decide +kernel
private theorem hPK_o48 : pluckerUGFast 65 19 19 9 84 1 = (215108, 3585760) := by
  apply pluckerUGFast_of_chunk hMF_o48 hsB_o48 hML_o48 hRL_o48
  rw [show 19 + 84 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o48_0]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o48_1]
  exact hPK_o48_2

-- Row win24.o49: S=48, D=65, w=19, t=19, u=9, g=12, A=95
private def cML_o49 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 74, 82, 89, 95, 100, 104, 107, 109]
private def rIL_o49 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem hMF_o49 : cFastB 19 19 9 84 19 19 = 110 := by decide +kernel
private theorem hsB_o49 : Nat.sqrt 110 = 10 := by decide +kernel
private theorem hML_o49 : buildCMid 19 19 9 84 (nmin (65 + 1) 19) 0 = cML_o49 := by decide +kernel
private theorem hRL_o49 : buildRInf 12 110 200 1 = rIL_o49 := by decide +kernel
private theorem hTS_o49 : triStatsFast 65 19 19 9 = (6215, 230505, 75680) := by decide +kernel
private theorem hTR_o49_0 : triRankChunk 48 19 19 9 66 0 0 = 89649 := by decide +kernel
private theorem hTR_o49 : triRankFastB 48 65 19 19 9 = 89649 := by
  apply triRankFastB_of_chunk
  exact hTR_o49_0
private theorem hPK_o49_0 : pluckerChunk 65 19 19 9 84 12 10 cML_o49 rIL_o49 110 40 63 0 0 = (105130, 2204536) := by decide +kernel
private theorem hPK_o49_1 : pluckerChunk 65 19 19 9 84 12 10 cML_o49 rIL_o49 110 40 23 105130 2204536 = (129951, 3275949) := by decide +kernel
private theorem hPK_o49_2 : pluckerChunk 65 19 19 9 84 12 10 cML_o49 rIL_o49 110 23 0 129951 3275949 = (129951, 3275949) := by decide +kernel
private theorem hPK_o49 : pluckerUGFast 65 19 19 9 84 12 = (129951, 3275949) := by
  apply pluckerUGFast_of_chunk hMF_o49 hsB_o49 hML_o49 hRL_o49
  rw [show 19 + 84 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o49_0]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o49_1]
  exact hPK_o49_2

private theorem oneBudget24 (h : ℕ) (hl : 3081 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨48,65,19,19,9,12,95⟩ 1 h := by
  have ht := (triStatsFast_eq 65 19 19 9).symm.trans hTS_o48
  have hr := (triRankFastB_eq 48 65 19 19 9).symm.trans hTR_o48
  have hp := (pluckerUGFast_eq 65 19 19 9 84 1 (by decide) (by decide +kernel)).symm.trans hPK_o48
  have hq := (pluckerUGFast_eq 65 19 19 9 84 12 (by decide) (by decide +kernel)).symm.trans hPK_o49
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (65 : ℕ) + 19 = 84 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win25.o50: S=50, D=68, w=20, t=20, u=9, g=2, A=100
private def cML_o50 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_o50 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112]
private theorem hMF_o50 : cFastB 20 20 9 88 20 20 = 120 := by decide +kernel
private theorem hsB_o50 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_o50 : buildCMid 20 20 9 88 (nmin (68 + 1) 20) 0 = cML_o50 := by decide +kernel
private theorem hRL_o50 : buildRInf 2 120 200 1 = rIL_o50 := by decide +kernel
private theorem hTS_o50 : triStatsFast 68 20 20 9 = (7080, 274910, 90505) := by decide +kernel
private theorem hTR_o50_0 : triRankChunk 50 20 20 9 69 0 0 = 105604 := by decide +kernel
private theorem hTR_o50 : triRankFastB 50 68 20 20 9 = 105604 := by
  apply triRankFastB_of_chunk
  exact hTR_o50_0
private theorem hPK_o50_0 : pluckerChunk 68 20 20 9 88 2 10 cML_o50 rIL_o50 120 40 68 0 0 = (158930, 1548809) := by decide +kernel
private theorem hPK_o50_1 : pluckerChunk 68 20 20 9 88 2 10 cML_o50 rIL_o50 120 40 28 158930 1548809 = (242176, 4433419) := by decide +kernel
private theorem hPK_o50_2 : pluckerChunk 68 20 20 9 88 2 10 cML_o50 rIL_o50 120 28 0 242176 4433419 = (242267, 4439270) := by decide +kernel
private theorem hPK_o50 : pluckerUGFast 68 20 20 9 88 2 = (242267, 4439270) := by
  apply pluckerUGFast_of_chunk hMF_o50 hsB_o50 hML_o50 hRL_o50
  rw [show 20 + 88 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o50_0]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o50_1]
  exact hPK_o50_2

-- Row win25.o51: S=50, D=68, w=20, t=20, u=9, g=12, A=100
private def cML_o51 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_o51 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem hMF_o51 : cFastB 20 20 9 88 20 20 = 120 := by decide +kernel
private theorem hsB_o51 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_o51 : buildCMid 20 20 9 88 (nmin (68 + 1) 20) 0 = cML_o51 := by decide +kernel
private theorem hRL_o51 : buildRInf 12 120 200 1 = rIL_o51 := by decide +kernel
private theorem hTS_o51 : triStatsFast 68 20 20 9 = (7080, 274910, 90505) := by decide +kernel
private theorem hTR_o51_0 : triRankChunk 50 20 20 9 69 0 0 = 105604 := by decide +kernel
private theorem hTR_o51 : triRankFastB 50 68 20 20 9 = 105604 := by
  apply triRankFastB_of_chunk
  exact hTR_o51_0
private theorem hPK_o51_0 : pluckerChunk 68 20 20 9 88 12 10 cML_o51 rIL_o51 120 40 68 0 0 = (121910, 2527391) := by decide +kernel
private theorem hPK_o51_1 : pluckerChunk 68 20 20 9 88 12 10 cML_o51 rIL_o51 120 40 28 121910 2527391 = (158234, 4103455) := by decide +kernel
private theorem hPK_o51_2 : pluckerChunk 68 20 20 9 88 12 10 cML_o51 rIL_o51 120 28 0 158234 4103455 = (158234, 4103455) := by decide +kernel
private theorem hPK_o51 : pluckerUGFast 68 20 20 9 88 12 = (158234, 4103455) := by
  apply pluckerUGFast_of_chunk hMF_o51 hsB_o51 hML_o51 hRL_o51
  rw [show 20 + 88 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o51_0]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o51_1]
  exact hPK_o51_2

private theorem oneBudget25 (h : ℕ) (hl : 3201 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨50,68,20,20,9,12,100⟩ 2 h := by
  have ht := (triStatsFast_eq 68 20 20 9).symm.trans hTS_o50
  have hr := (triRankFastB_eq 50 68 20 20 9).symm.trans hTR_o50
  have hp := (pluckerUGFast_eq 68 20 20 9 88 2 (by decide) (by decide +kernel)).symm.trans hPK_o50
  have hq := (pluckerUGFast_eq 68 20 20 9 88 12 (by decide) (by decide +kernel)).symm.trans hPK_o51
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (68 : ℕ) + 20 = 88 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win26.o52: S=75, D=103, w=29, t=29, u=10, g=10, A=116
private def cML_o52 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_o52 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215]
private theorem hMF_o52 : cFastB 29 29 10 132 29 29 = 220 := by decide +kernel
private theorem hsB_o52 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem hML_o52 : buildCMid 29 29 10 132 (nmin (103 + 1) 29) 0 = cML_o52 := by decide +kernel
private theorem hRL_o52 : buildRInf 10 220 200 1 = rIL_o52 := by decide +kernel
private theorem hTS_o52 : triStatsFast 103 29 29 10 = (19690, 1152030, 354750) := by decide +kernel
private theorem hTR_o52_0 : triRankChunk 75 29 29 10 80 24 0 = 312190 := by decide +kernel
private theorem hTR_o52_1 : triRankChunk 75 29 29 10 24 0 312190 = 436260 := by decide +kernel
private theorem hTR_o52 : triRankFastB 75 103 29 29 10 = 436260 := by
  apply triRankFastB_of_chunk
  rw [show 103 + 1 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o52_0]
  exact hTR_o52_1
private theorem hPK_o52_0 : pluckerChunk 103 29 29 10 132 10 14 cML_o52 rIL_o52 220 40 121 0 0 = (355492, 5753413) := by decide +kernel
private theorem hPK_o52_1 : pluckerChunk 103 29 29 10 132 10 14 cML_o52 rIL_o52 220 40 81 355492 5753413 = (748692, 22309813) := by decide +kernel
private theorem hPK_o52_2 : pluckerChunk 103 29 29 10 132 10 14 cML_o52 rIL_o52 220 40 41 748692 22309813 = (817747, 27450752) := by decide +kernel
private theorem hPK_o52_3 : pluckerChunk 103 29 29 10 132 10 14 cML_o52 rIL_o52 220 40 1 817747 27450752 = (817747, 27450752) := by decide +kernel
private theorem hPK_o52_4 : pluckerChunk 103 29 29 10 132 10 14 cML_o52 rIL_o52 220 1 0 817747 27450752 = (817747, 27450752) := by decide +kernel
private theorem hPK_o52 : pluckerUGFast 103 29 29 10 132 10 = (817747, 27450752) := by
  apply pluckerUGFast_of_chunk hMF_o52 hsB_o52 hML_o52 hRL_o52
  rw [show 29 + 132 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o52_0]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o52_1]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o52_2]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o52_3]
  exact hPK_o52_4

-- Row win26.o53: S=75, D=103, w=29, t=29, u=10, g=12, A=116
private def cML_o53 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_o53 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207]
private theorem hMF_o53 : cFastB 29 29 10 132 29 29 = 220 := by decide +kernel
private theorem hsB_o53 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem hML_o53 : buildCMid 29 29 10 132 (nmin (103 + 1) 29) 0 = cML_o53 := by decide +kernel
private theorem hRL_o53 : buildRInf 12 220 200 1 = rIL_o53 := by decide +kernel
private theorem hTS_o53 : triStatsFast 103 29 29 10 = (19690, 1152030, 354750) := by decide +kernel
private theorem hTR_o53_0 : triRankChunk 75 29 29 10 80 24 0 = 312190 := by decide +kernel
private theorem hTR_o53_1 : triRankChunk 75 29 29 10 24 0 312190 = 436260 := by decide +kernel
private theorem hTR_o53 : triRankFastB 75 103 29 29 10 = 436260 := by
  apply triRankFastB_of_chunk
  rw [show 103 + 1 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o53_0]
  exact hTR_o53_1
private theorem hPK_o53_0 : pluckerChunk 103 29 29 10 132 12 14 cML_o53 rIL_o53 220 40 121 0 0 = (345701, 6306651) := by decide +kernel
private theorem hPK_o53_1 : pluckerChunk 103 29 29 10 132 12 14 cML_o53 rIL_o53 220 40 81 345701 6306651 = (719661, 22825091) := by decide +kernel
private theorem hPK_o53_2 : pluckerChunk 103 29 29 10 132 12 14 cML_o53 rIL_o53 220 40 41 719661 22825091 = (777198, 27200521) := by decide +kernel
private theorem hPK_o53_3 : pluckerChunk 103 29 29 10 132 12 14 cML_o53 rIL_o53 220 40 1 777198 27200521 = (777198, 27200521) := by decide +kernel
private theorem hPK_o53_4 : pluckerChunk 103 29 29 10 132 12 14 cML_o53 rIL_o53 220 1 0 777198 27200521 = (777198, 27200521) := by decide +kernel
private theorem hPK_o53 : pluckerUGFast 103 29 29 10 132 12 = (777198, 27200521) := by
  apply pluckerUGFast_of_chunk hMF_o53 hsB_o53 hML_o53 hRL_o53
  rw [show 29 + 132 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o53_0]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o53_1]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o53_2]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o53_3]
  exact hPK_o53_4

private theorem oneBudget26 (h : ℕ) (hl : 3301 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨75,103,29,29,10,12,116⟩ 10 h := by
  have ht := (triStatsFast_eq 103 29 29 10).symm.trans hTS_o52
  have hr := (triRankFastB_eq 75 103 29 29 10).symm.trans hTR_o52
  have hp := (pluckerUGFast_eq 103 29 29 10 132 10 (by decide) (by decide +kernel)).symm.trans hPK_o52
  have hq := (pluckerUGFast_eq 103 29 29 10 132 12 (by decide) (by decide +kernel)).symm.trans hPK_o53
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (103 : ℕ) + 29 = 132 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win27.o54: S=73, D=100, w=29, t=29, u=10, g=10, A=116
private def cML_o54 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_o54 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215]
private theorem hMF_o54 : cFastB 29 29 10 129 29 29 = 220 := by decide +kernel
private theorem hsB_o54 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem hML_o54 : buildCMid 29 29 10 129 (nmin (100 + 1) 29) 0 = cML_o54 := by decide +kernel
private theorem hRL_o54 : buildRInf 10 220 200 1 = rIL_o54 := by decide +kernel
private theorem hTS_o54 : triStatsFast 100 29 29 10 = (19030, 1084710, 342540) := by decide +kernel
private theorem hTR_o54_0 : triRankChunk 73 29 29 10 80 21 0 = 319349 := by decide +kernel
private theorem hTR_o54_1 : triRankChunk 73 29 29 10 21 0 319349 = 409859 := by decide +kernel
private theorem hTR_o54 : triRankFastB 73 100 29 29 10 = 409859 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o54_0]
  exact hTR_o54_1
private theorem hPK_o54_0 : pluckerChunk 100 29 29 10 129 10 14 cML_o54 rIL_o54 220 40 118 0 0 = (341302, 5521339) := by decide +kernel
private theorem hPK_o54_1 : pluckerChunk 100 29 29 10 129 10 14 cML_o54 rIL_o54 220 40 78 341302 5521339 = (708102, 20894539) := by decide +kernel
private theorem hPK_o54_2 : pluckerChunk 100 29 29 10 129 10 14 cML_o54 rIL_o54 220 40 38 708102 20894539 = (761857, 24851998) := by decide +kernel
private theorem hPK_o54_3 : pluckerChunk 100 29 29 10 129 10 14 cML_o54 rIL_o54 220 38 0 761857 24851998 = (761857, 24851998) := by decide +kernel
private theorem hPK_o54 : pluckerUGFast 100 29 29 10 129 10 = (761857, 24851998) := by
  apply pluckerUGFast_of_chunk hMF_o54 hsB_o54 hML_o54 hRL_o54
  rw [show 29 + 129 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o54_0]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o54_1]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o54_2]
  exact hPK_o54_3

-- Row win27.o55: S=73, D=100, w=29, t=29, u=10, g=12, A=116
private def cML_o55 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_o55 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207]
private theorem hMF_o55 : cFastB 29 29 10 129 29 29 = 220 := by decide +kernel
private theorem hsB_o55 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem hML_o55 : buildCMid 29 29 10 129 (nmin (100 + 1) 29) 0 = cML_o55 := by decide +kernel
private theorem hRL_o55 : buildRInf 12 220 200 1 = rIL_o55 := by decide +kernel
private theorem hTS_o55 : triStatsFast 100 29 29 10 = (19030, 1084710, 342540) := by decide +kernel
private theorem hTR_o55_0 : triRankChunk 73 29 29 10 80 21 0 = 319349 := by decide +kernel
private theorem hTR_o55_1 : triRankChunk 73 29 29 10 21 0 319349 = 409859 := by decide +kernel
private theorem hTR_o55 : triRankFastB 73 100 29 29 10 = 409859 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o55_0]
  exact hTR_o55_1
private theorem hPK_o55_0 : pluckerChunk 100 29 29 10 129 12 14 cML_o55 rIL_o55 220 40 118 0 0 = (331511, 6045204) := by decide +kernel
private theorem hPK_o55_1 : pluckerChunk 100 29 29 10 129 12 14 cML_o55 rIL_o55 220 40 78 331511 6045204 = (679071, 21322724) := by decide +kernel
private theorem hPK_o55_2 : pluckerChunk 100 29 29 10 129 12 14 cML_o55 rIL_o55 220 40 38 679071 21322724 = (722751, 24609795) := by decide +kernel
private theorem hPK_o55_3 : pluckerChunk 100 29 29 10 129 12 14 cML_o55 rIL_o55 220 38 0 722751 24609795 = (722751, 24609795) := by decide +kernel
private theorem hPK_o55 : pluckerUGFast 100 29 29 10 129 12 = (722751, 24609795) := by
  apply pluckerUGFast_of_chunk hMF_o55 hsB_o55 hML_o55 hRL_o55
  rw [show 29 + 129 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o55_0]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o55_1]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o55_2]
  exact hPK_o55_3

private theorem oneBudget27 (h : ℕ) (hl : 3376 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨73,100,29,29,10,12,116⟩ 10 h := by
  have ht := (triStatsFast_eq 100 29 29 10).symm.trans hTS_o54
  have hr := (triRankFastB_eq 73 100 29 29 10).symm.trans hTR_o54
  have hp := (pluckerUGFast_eq 100 29 29 10 129 10 (by decide) (by decide +kernel)).symm.trans hPK_o54
  have hq := (pluckerUGFast_eq 100 29 29 10 129 12 (by decide) (by decide +kernel)).symm.trans hPK_o55
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (100 : ℕ) + 29 = 129 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win28.o56: S=75, D=103, w=28, t=28, u=10, g=10, A=116
private def cML_o56 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 164, 173, 181, 188, 194, 199, 203, 206, 208]
private def rIL_o56 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196]
private theorem hMF_o56 : cFastB 28 28 10 131 28 28 = 209 := by decide +kernel
private theorem hsB_o56 : Nat.sqrt 209 = 14 := by decide +kernel
private theorem hML_o56 : buildCMid 28 28 10 131 (nmin (103 + 1) 28) 0 = cML_o56 := by decide +kernel
private theorem hRL_o56 : buildRInf 10 209 200 1 = rIL_o56 := by decide +kernel
private theorem hTS_o56 : triStatsFast 103 28 28 10 = (18810, 1096205, 329230) := by decide +kernel
private theorem hTR_o56_0 : triRankChunk 75 28 28 10 80 24 0 = 295819 := by decide +kernel
private theorem hTR_o56_1 : triRankChunk 75 28 28 10 24 0 295819 = 419089 := by decide +kernel
private theorem hTR_o56 : triRankFastB 75 103 28 28 10 = 419089 := by
  apply triRankFastB_of_chunk
  rw [show 103 + 1 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o56_0]
  exact hTR_o56_1
private theorem hPK_o56_0 : pluckerChunk 103 28 28 10 131 10 14 cML_o56 rIL_o56 209 40 119 0 0 = (346326, 5700163) := by decide +kernel
private theorem hPK_o56_1 : pluckerChunk 103 28 28 10 131 10 14 cML_o56 rIL_o56 209 40 79 346326 5700163 = (717106, 21604663) := by decide +kernel
private theorem hPK_o56_2 : pluckerChunk 103 28 28 10 131 10 14 cML_o56 rIL_o56 209 40 39 717106 21604663 = (780891, 26393694) := by decide +kernel
private theorem hPK_o56_3 : pluckerChunk 103 28 28 10 131 10 14 cML_o56 rIL_o56 209 39 0 780891 26393694 = (780891, 26393694) := by decide +kernel
private theorem hPK_o56 : pluckerUGFast 103 28 28 10 131 10 = (780891, 26393694) := by
  apply pluckerUGFast_of_chunk hMF_o56 hsB_o56 hML_o56 hRL_o56
  rw [show 28 + 131 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o56_0]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o56_1]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o56_2]
  exact hPK_o56_3

-- Row win28.o57: S=75, D=103, w=28, t=28, u=10, g=12, A=116
private def cML_o57 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 164, 173, 181, 188, 194, 199, 203, 206, 208]
private def rIL_o57 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207]
private theorem hMF_o57 : cFastB 28 28 10 131 28 28 = 209 := by decide +kernel
private theorem hsB_o57 : Nat.sqrt 209 = 14 := by decide +kernel
private theorem hML_o57 : buildCMid 28 28 10 131 (nmin (103 + 1) 28) 0 = cML_o57 := by decide +kernel
private theorem hRL_o57 : buildRInf 12 209 200 1 = rIL_o57 := by decide +kernel
private theorem hTS_o57 : triStatsFast 103 28 28 10 = (18810, 1096205, 329230) := by decide +kernel
private theorem hTR_o57_0 : triRankChunk 75 28 28 10 80 24 0 = 295819 := by decide +kernel
private theorem hTR_o57_1 : triRankChunk 75 28 28 10 24 0 295819 = 419089 := by decide +kernel
private theorem hTR_o57 : triRankFastB 75 103 28 28 10 = 419089 := by
  apply triRankFastB_of_chunk
  rw [show 103 + 1 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o57_0]
  exact hTR_o57_1
private theorem hPK_o57_0 : pluckerChunk 103 28 28 10 131 12 14 cML_o57 rIL_o57 209 40 119 0 0 = (336767, 6237077) := by decide +kernel
private theorem hPK_o57_1 : pluckerChunk 103 28 28 10 131 12 14 cML_o57 rIL_o57 209 40 79 336767 6237077 = (689387, 22084257) := by decide +kernel
private theorem hPK_o57_2 : pluckerChunk 103 28 28 10 131 12 14 cML_o57 rIL_o57 209 40 39 689387 22084257 = (742458, 26152716) := by decide +kernel
private theorem hPK_o57_3 : pluckerChunk 103 28 28 10 131 12 14 cML_o57 rIL_o57 209 39 0 742458 26152716 = (742458, 26152716) := by decide +kernel
private theorem hPK_o57 : pluckerUGFast 103 28 28 10 131 12 = (742458, 26152716) := by
  apply pluckerUGFast_of_chunk hMF_o57 hsB_o57 hML_o57 hRL_o57
  rw [show 28 + 131 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o57_0]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o57_1]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o57_2]
  exact hPK_o57_3

private theorem oneBudget28 (h : ℕ) (hl : 3451 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨75,103,28,28,10,12,116⟩ 10 h := by
  have ht := (triStatsFast_eq 103 28 28 10).symm.trans hTS_o56
  have hr := (triRankFastB_eq 75 103 28 28 10).symm.trans hTR_o56
  have hp := (pluckerUGFast_eq 103 28 28 10 131 10 (by decide) (by decide +kernel)).symm.trans hPK_o56
  have hq := (pluckerUGFast_eq 103 28 28 10 131 12 (by decide) (by decide +kernel)).symm.trans hPK_o57
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (103 : ℕ) + 28 = 131 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win29.o58: S=72, D=99, w=28, t=28, u=10, g=10, A=116
private def cML_o58 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 164, 173, 181, 188, 194, 199, 203, 206, 208]
private def rIL_o58 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196]
private theorem hMF_o58 : cFastB 28 28 10 127 28 28 = 209 := by decide +kernel
private theorem hsB_o58 : Nat.sqrt 209 = 14 := by decide +kernel
private theorem hML_o58 : buildCMid 28 28 10 127 (nmin (99 + 1) 28) 0 = cML_o58 := by decide +kernel
private theorem hRL_o58 : buildRInf 10 209 200 1 = rIL_o58 := by decide +kernel
private theorem hTS_o58 : triStatsFast 99 28 28 10 = (17974, 1011351, 314226) := by decide +kernel
private theorem hTR_o58_0 : triRankChunk 72 28 28 10 80 20 0 = 301662 := by decide +kernel
private theorem hTR_o58_1 : triRankChunk 72 28 28 10 20 0 301662 = 381469 := by decide +kernel
private theorem hTR_o58 : triRankFastB 72 99 28 28 10 = 381469 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o58_0]
  exact hTR_o58_1
private theorem hPK_o58_0 : pluckerChunk 99 28 28 10 127 10 14 cML_o58 rIL_o58 209 40 115 0 0 = (327890, 5392787) := by decide +kernel
private theorem hPK_o58_1 : pluckerChunk 99 28 28 10 127 10 14 cML_o58 rIL_o58 209 40 75 327890 5392787 = (665230, 19770807) := by decide +kernel
private theorem hPK_o58_2 : pluckerChunk 99 28 28 10 127 10 14 cML_o58 rIL_o58 209 40 35 665230 19770807 = (710329, 23107112) := by decide +kernel
private theorem hPK_o58_3 : pluckerChunk 99 28 28 10 127 10 14 cML_o58 rIL_o58 209 35 0 710329 23107112 = (710329, 23107112) := by decide +kernel
private theorem hPK_o58 : pluckerUGFast 99 28 28 10 127 10 = (710329, 23107112) := by
  apply pluckerUGFast_of_chunk hMF_o58 hsB_o58 hML_o58 hRL_o58
  rw [show 28 + 127 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o58_0]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o58_1]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o58_2]
  exact hPK_o58_3

-- Row win29.o59: S=72, D=99, w=28, t=28, u=10, g=12, A=116
private def cML_o59 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 164, 173, 181, 188, 194, 199, 203, 206, 208]
private def rIL_o59 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207]
private theorem hMF_o59 : cFastB 28 28 10 127 28 28 = 209 := by decide +kernel
private theorem hsB_o59 : Nat.sqrt 209 = 14 := by decide +kernel
private theorem hML_o59 : buildCMid 28 28 10 127 (nmin (99 + 1) 28) 0 = cML_o59 := by decide +kernel
private theorem hRL_o59 : buildRInf 12 209 200 1 = rIL_o59 := by decide +kernel
private theorem hTS_o59 : triStatsFast 99 28 28 10 = (17974, 1011351, 314226) := by decide +kernel
private theorem hTR_o59_0 : triRankChunk 72 28 28 10 80 20 0 = 301662 := by decide +kernel
private theorem hTR_o59_1 : triRankChunk 72 28 28 10 20 0 301662 = 381469 := by decide +kernel
private theorem hTR_o59 : triRankFastB 72 99 28 28 10 = 381469 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o59_0]
  exact hTR_o59_1
private theorem hPK_o59_0 : pluckerChunk 99 28 28 10 127 12 14 cML_o59 rIL_o59 209 40 115 0 0 = (318331, 5891465) := by decide +kernel
private theorem hPK_o59_1 : pluckerChunk 99 28 28 10 127 12 14 cML_o59 rIL_o59 209 40 75 318331 5891465 = (637511, 20139525) := by decide +kernel
private theorem hPK_o59_2 : pluckerChunk 99 28 28 10 127 12 14 cML_o59 rIL_o59 209 40 35 637511 20139525 = (673712, 22876486) := by decide +kernel
private theorem hPK_o59_3 : pluckerChunk 99 28 28 10 127 12 14 cML_o59 rIL_o59 209 35 0 673712 22876486 = (673712, 22876486) := by decide +kernel
private theorem hPK_o59 : pluckerUGFast 99 28 28 10 127 12 = (673712, 22876486) := by
  apply pluckerUGFast_of_chunk hMF_o59 hsB_o59 hML_o59 hRL_o59
  rw [show 28 + 127 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o59_0]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o59_1]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o59_2]
  exact hPK_o59_3

private theorem oneBudget29 (h : ℕ) (hl : 3511 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨72,99,28,28,10,12,116⟩ 10 h := by
  have ht := (triStatsFast_eq 99 28 28 10).symm.trans hTS_o58
  have hr := (triRankFastB_eq 72 99 28 28 10).symm.trans hTR_o58
  have hp := (pluckerUGFast_eq 99 28 28 10 127 10 (by decide) (by decide +kernel)).symm.trans hPK_o58
  have hq := (pluckerUGFast_eq 99 28 28 10 127 12 (by decide) (by decide +kernel)).symm.trans hPK_o59
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (99 : ℕ) + 28 = 127 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win30.o60: S=72, D=98, w=28, t=28, u=10, g=10, A=116
private def cML_o60 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 164, 173, 181, 188, 194, 199, 203, 206, 208]
private def rIL_o60 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196]
private theorem hMF_o60 : cFastB 28 28 10 126 28 28 = 209 := by decide +kernel
private theorem hsB_o60 : Nat.sqrt 209 = 14 := by decide +kernel
private theorem hML_o60 : buildCMid 28 28 10 126 (nmin (98 + 1) 28) 0 = cML_o60 := by decide +kernel
private theorem hRL_o60 : buildRInf 10 209 200 1 = rIL_o60 := by decide +kernel
private theorem hTS_o60 : triStatsFast 98 28 28 10 = (17765, 990660, 310475) := by decide +kernel
private theorem hTR_o60_0 : triRankChunk 72 28 28 10 80 19 0 = 310353 := by decide +kernel
private theorem hTR_o60_1 : triRankChunk 72 28 28 10 19 0 310353 = 381468 := by decide +kernel
private theorem hTR_o60 : triRankFastB 72 98 28 28 10 = 381468 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o60_0]
  exact hTR_o60_1
private theorem hPK_o60_0 : pluckerChunk 98 28 28 10 126 10 14 cML_o60 rIL_o60 209 40 114 0 0 = (323281, 5315943) := by decide +kernel
private theorem hPK_o60_1 : pluckerChunk 98 28 28 10 126 10 14 cML_o60 rIL_o60 209 40 74 323281 5315943 = (652261, 19312343) := by decide +kernel
private theorem hPK_o60_2 : pluckerChunk 98 28 28 10 126 10 14 cML_o60 rIL_o60 209 40 34 652261 19312343 = (693211, 22330924) := by decide +kernel
private theorem hPK_o60_3 : pluckerChunk 98 28 28 10 126 10 14 cML_o60 rIL_o60 209 34 0 693211 22330924 = (693211, 22330924) := by decide +kernel
private theorem hPK_o60 : pluckerUGFast 98 28 28 10 126 10 = (693211, 22330924) := by
  apply pluckerUGFast_of_chunk hMF_o60 hsB_o60 hML_o60 hRL_o60
  rw [show 28 + 126 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o60_0]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o60_1]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o60_2]
  exact hPK_o60_3

-- Row win30.o61: S=72, D=98, w=28, t=28, u=10, g=12, A=116
private def cML_o61 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 164, 173, 181, 188, 194, 199, 203, 206, 208]
private def rIL_o61 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207]
private theorem hMF_o61 : cFastB 28 28 10 126 28 28 = 209 := by decide +kernel
private theorem hsB_o61 : Nat.sqrt 209 = 14 := by decide +kernel
private theorem hML_o61 : buildCMid 28 28 10 126 (nmin (98 + 1) 28) 0 = cML_o61 := by decide +kernel
private theorem hRL_o61 : buildRInf 12 209 200 1 = rIL_o61 := by decide +kernel
private theorem hTS_o61 : triStatsFast 98 28 28 10 = (17765, 990660, 310475) := by decide +kernel
private theorem hTR_o61_0 : triRankChunk 72 28 28 10 80 19 0 = 310353 := by decide +kernel
private theorem hTR_o61_1 : triRankChunk 72 28 28 10 19 0 310353 = 381468 := by decide +kernel
private theorem hTR_o61 : triRankFastB 72 98 28 28 10 = 381468 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o61_0]
  exact hTR_o61_1
private theorem hPK_o61_0 : pluckerChunk 98 28 28 10 126 12 14 cML_o61 rIL_o61 209 40 114 0 0 = (313722, 5805062) := by decide +kernel
private theorem hPK_o61_1 : pluckerChunk 98 28 28 10 126 12 14 cML_o61 rIL_o61 209 40 74 313722 5805062 = (624542, 19653342) := by decide +kernel
private theorem hPK_o61_2 : pluckerChunk 98 28 28 10 126 12 14 cML_o61 rIL_o61 209 40 34 624542 19653342 = (657048, 22102886) := by decide +kernel
private theorem hPK_o61_3 : pluckerChunk 98 28 28 10 126 12 14 cML_o61 rIL_o61 209 34 0 657048 22102886 = (657048, 22102886) := by decide +kernel
private theorem hPK_o61 : pluckerUGFast 98 28 28 10 126 12 = (657048, 22102886) := by
  apply pluckerUGFast_of_chunk hMF_o61 hsB_o61 hML_o61 hRL_o61
  rw [show 28 + 126 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o61_0]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o61_1]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o61_2]
  exact hPK_o61_3

private theorem oneBudget30 (h : ℕ) (hl : 3550 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨72,98,28,28,10,12,116⟩ 10 h := by
  have ht := (triStatsFast_eq 98 28 28 10).symm.trans hTS_o60
  have hr := (triRankFastB_eq 72 98 28 28 10).symm.trans hTR_o60
  have hp := (pluckerUGFast_eq 98 28 28 10 126 10 (by decide) (by decide +kernel)).symm.trans hPK_o60
  have hq := (pluckerUGFast_eq 98 28 28 10 126 12 (by decide) (by decide +kernel)).symm.trans hPK_o61
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (98 : ℕ) + 28 = 126 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

-- Row win31.o62: S=71, D=97, w=28, t=28, u=10, g=10, A=116
private def cML_o62 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 164, 173, 181, 188, 194, 199, 203, 206, 208]
private def rIL_o62 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196]
private theorem hMF_o62 : cFastB 28 28 10 125 28 28 = 209 := by decide +kernel
private theorem hsB_o62 : Nat.sqrt 209 = 14 := by decide +kernel
private theorem hML_o62 : buildCMid 28 28 10 125 (nmin (97 + 1) 28) 0 = cML_o62 := by decide +kernel
private theorem hRL_o62 : buildRInf 10 209 200 1 = rIL_o62 := by decide +kernel
private theorem hTS_o62 : triStatsFast 97 28 28 10 = (17556, 970178, 306724) := by decide +kernel
private theorem hTR_o62_0 : triRankChunk 71 28 28 10 80 18 0 = 307603 := by decide +kernel
private theorem hTR_o62_1 : triRankChunk 71 28 28 10 18 0 307603 = 369346 := by decide +kernel
private theorem hTR_o62 : triRankFastB 71 97 28 28 10 = 369346 := by
  apply triRankFastB_of_chunk
  rw [show 97 + 1 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o62_0]
  exact hTR_o62_1
private theorem hPK_o62_0 : pluckerChunk 97 28 28 10 125 10 14 cML_o62 rIL_o62 209 40 113 0 0 = (318672, 5239099) := by decide +kernel
private theorem hPK_o62_1 : pluckerChunk 97 28 28 10 125 10 14 cML_o62 rIL_o62 209 40 73 318672 5239099 = (639292, 18853879) := by decide +kernel
private theorem hPK_o62_2 : pluckerChunk 97 28 28 10 125 10 14 cML_o62 rIL_o62 209 40 33 639292 18853879 = (676302, 21572501) := by decide +kernel
private theorem hPK_o62_3 : pluckerChunk 97 28 28 10 125 10 14 cML_o62 rIL_o62 209 33 0 676302 21572501 = (676302, 21572501) := by decide +kernel
private theorem hPK_o62 : pluckerUGFast 97 28 28 10 125 10 = (676302, 21572501) := by
  apply pluckerUGFast_of_chunk hMF_o62 hsB_o62 hML_o62 hRL_o62
  rw [show 28 + 125 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o62_0]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o62_1]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o62_2]
  exact hPK_o62_3

-- Row win31.o63: S=71, D=97, w=28, t=28, u=10, g=12, A=116
private def cML_o63 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 164, 173, 181, 188, 194, 199, 203, 206, 208]
private def rIL_o63 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207]
private theorem hMF_o63 : cFastB 28 28 10 125 28 28 = 209 := by decide +kernel
private theorem hsB_o63 : Nat.sqrt 209 = 14 := by decide +kernel
private theorem hML_o63 : buildCMid 28 28 10 125 (nmin (97 + 1) 28) 0 = cML_o63 := by decide +kernel
private theorem hRL_o63 : buildRInf 12 209 200 1 = rIL_o63 := by decide +kernel
private theorem hTS_o63 : triStatsFast 97 28 28 10 = (17556, 970178, 306724) := by decide +kernel
private theorem hTR_o63_0 : triRankChunk 71 28 28 10 80 18 0 = 307603 := by decide +kernel
private theorem hTR_o63_1 : triRankChunk 71 28 28 10 18 0 307603 = 369346 := by decide +kernel
private theorem hTR_o63 : triRankFastB 71 97 28 28 10 = 369346 := by
  apply triRankFastB_of_chunk
  rw [show 97 + 1 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o63_0]
  exact hTR_o63_1
private theorem hPK_o63_0 : pluckerChunk 97 28 28 10 125 12 14 cML_o63 rIL_o63 209 40 113 0 0 = (309113, 5718659) := by decide +kernel
private theorem hPK_o63_1 : pluckerChunk 97 28 28 10 125 12 14 cML_o63 rIL_o63 209 40 73 309113 5718659 = (611573, 19167159) := by decide +kernel
private theorem hPK_o63_2 : pluckerChunk 97 28 28 10 125 12 14 cML_o63 rIL_o63 209 40 33 611573 19167159 = (640593, 21347051) := by decide +kernel
private theorem hPK_o63_3 : pluckerChunk 97 28 28 10 125 12 14 cML_o63 rIL_o63 209 33 0 640593 21347051 = (640593, 21347051) := by decide +kernel
private theorem hPK_o63 : pluckerUGFast 97 28 28 10 125 12 = (640593, 21347051) := by
  apply pluckerUGFast_of_chunk hMF_o63 hsB_o63 hML_o63 hRL_o63
  rw [show 28 + 125 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o63_0]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o63_1]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o63_2]
  exact hPK_o63_3

private theorem oneBudget31 (h : ℕ) (hl : 3570 ≤ h) (hu : h ≤ 3578) :
    asymSurplus ⟨71,97,28,28,10,12,116⟩ 10 h := by
  have ht := (triStatsFast_eq 97 28 28 10).symm.trans hTS_o62
  have hr := (triRankFastB_eq 71 97 28 28 10).symm.trans hTR_o62
  have hp := (pluckerUGFast_eq 97 28 28 10 125 10 (by decide) (by decide +kernel)).symm.trans hPK_o62
  have hq := (pluckerUGFast_eq 97 28 28 10 125 12 (by decide) (by decide +kernel)).symm.trans hPK_o63
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (97 : ℕ) + 28 = 125 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

theorem budgetE22 (i : Fin 25) {h : ℕ} (hlo : (win i).lo ≤ h) (hhi : h ≤ (win i).hi) :
    0 < h ∧ asymSurplus (eRow22 (win i).hi) (eOrder22 (win i).hi) h := by
  have hmin : ∀ j, 1101 ≤ (win j).lo := by intro j; fin_cases j <;> decide
  have h1 := (hmin i).trans hlo
  refine ⟨by omega, ?_⟩
  fin_cases i
  · exact oneBudget7 h ((by decide : 1101 ≤ (win 0).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget8 h ((by decide : 1201 ≤ (win 1).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget9 h ((by decide : 1276 ≤ (win 2).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget10 h ((by decide : 1401 ≤ (win 3).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget11 h ((by decide : 1481 ≤ (win 4).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget12 h ((by decide : 1561 ≤ (win 5).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget13 h ((by decide : 1661 ≤ (win 6).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget14 h ((by decide : 1781 ≤ (win 7).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget15 h ((by decide : 1941 ≤ (win 8).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget16 h ((by decide : 2111 ≤ (win 9).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget17 h ((by decide : 2281 ≤ (win 10).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget18 h ((by decide : 2366 ≤ (win 11).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget19 h ((by decide : 2451 ≤ (win 12).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget20 h ((by decide : 2551 ≤ (win 13).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget21 h ((by decide : 2701 ≤ (win 14).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget22 h ((by decide : 2831 ≤ (win 15).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget23 h ((by decide : 2961 ≤ (win 16).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget24 h ((by decide : 3081 ≤ (win 17).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget25 h ((by decide : 3201 ≤ (win 18).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget26 h ((by decide : 3301 ≤ (win 19).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget27 h ((by decide : 3376 ≤ (win 20).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget28 h ((by decide : 3451 ≤ (win 21).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget29 h ((by decide : 3511 ≤ (win 22).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget30 h ((by decide : 3550 ≤ (win 23).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget31 h ((by decide : 3570 ≤ (win 24).lo).trans hlo) (hhi.trans (by decide))

end Koala7000.MiddleBanks
