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


-- Row win0.o0: S=114, D=155, w=48, t=48, u=21, g=21, A=130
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

-- Row win0.o1: S=114, D=155, w=48, t=48, u=21, g=20, A=130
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

private theorem oneBudget0 (h : ℕ) (hl : 1058 ≤ h) (hu : h ≤ 2550) :
    asymSurplus ⟨114, 155, 48, 48, 21, 20, 130⟩ 21 h := by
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


-- Row win13.o2: S=114, D=155, w=48, t=48, u=21, g=21, A=127
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 406, 426, 445, 463, 480, 496, 511, 525, 538, 550, 561, 571, 580, 588, 595, 601, 606, 610, 613, 615]
private def rIL_o2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603]
private theorem hMF_o2 : cFastB 48 48 21 203 48 48 = 616 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 616 = 24 := by decide +kernel
private theorem hML_o2 : buildCMid 48 48 21 203 (nmin (155 + 1) 48) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 21 616 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 155 48 48 21 = (81312, 7244930, 2506504) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 114 48 48 21 80 76 0 = 616242 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 114 48 48 21 76 0 616242 = 2715031 := by decide +kernel
private theorem hTR_o2 : triRankFastB 114 155 48 48 21 = 2715031 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 155 48 48 21 203 21 24 cML_o2 rIL_o2 616 40 211 0 0 = (692951, 17344381) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 155 48 48 21 203 21 24 cML_o2 rIL_o2 616 40 171 692951 17344381 = (2896388, 103404613) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 155 48 48 21 203 21 24 cML_o2 rIL_o2 616 40 131 2896388 103404613 = (4207588, 204135933) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 155 48 48 21 203 21 24 cML_o2 rIL_o2 616 40 91 4207588 204135933 = (4561734, 243915082) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 155 48 48 21 203 21 24 cML_o2 rIL_o2 616 40 51 4561734 243915082 = (4561955, 243948141) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 155 48 48 21 203 21 24 cML_o2 rIL_o2 616 40 11 4561955 243948141 = (4561955, 243948141) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 155 48 48 21 203 21 24 cML_o2 rIL_o2 616 11 0 4561955 243948141 = (4561955, 243948141) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 155 48 48 21 203 21 = (4561955, 243948141) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 48 + 203 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6

-- Row win13.o3: S=114, D=155, w=48, t=48, u=21, g=20, A=127
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 406, 426, 445, 463, 480, 496, 511, 525, 538, 550, 561, 571, 580, 588, 595, 601, 606, 610, 613, 615]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595]
private theorem hMF_o3 : cFastB 48 48 21 203 48 48 = 616 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 616 = 24 := by decide +kernel
private theorem hML_o3 : buildCMid 48 48 21 203 (nmin (155 + 1) 48) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 20 616 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 155 48 48 21 = (81312, 7244930, 2506504) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 114 48 48 21 80 76 0 = 616242 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 114 48 48 21 76 0 616242 = 2715031 := by decide +kernel
private theorem hTR_o3 : triRankFastB 114 155 48 48 21 = 2715031 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  exact hTR_o3_1
private theorem hPK_o3_0 : pluckerChunk 155 48 48 21 203 20 24 cML_o3 rIL_o3 616 40 211 0 0 = (698901, 16794069) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 155 48 48 21 203 20 24 cML_o3 rIL_o3 616 40 171 698901 16794069 = (2927224, 101525988) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 155 48 48 21 203 20 24 cML_o3 rIL_o3 616 40 131 2927224 101525988 = (4264504, 202886268) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 155 48 48 21 203 20 24 cML_o3 rIL_o3 616 40 91 4264504 202886268 = (4640583, 244824143) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 155 48 48 21 203 20 24 cML_o3 rIL_o3 616 40 51 4640583 244824143 = (4641139, 244906346) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 155 48 48 21 203 20 24 cML_o3 rIL_o3 616 40 11 4641139 244906346 = (4641139, 244906346) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 155 48 48 21 203 20 24 cML_o3 rIL_o3 616 11 0 4641139 244906346 = (4641139, 244906346) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 155 48 48 21 203 20 = (4641139, 244906346) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 48 + 203 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6

private theorem oneBudget1 (h : ℕ) (hl : 2551 ≤ h) (hu : h ≤ 3200) :
    asymSurplus ⟨114, 155, 48, 48, 21, 20, 127⟩ 21 h := by
  have ht := (triStatsFast_eq 155 48 48 21).symm.trans hTS_o2
  have hr := (triRankFastB_eq 114 155 48 48 21).symm.trans hTR_o2
  have hp := (pluckerUGFast_eq 155 48 48 21 203 21 (by decide) (by decide +kernel)).symm.trans hPK_o2
  have hq := (pluckerUGFast_eq 155 48 48 21 203 20 (by decide) (by decide +kernel)).symm.trans hPK_o3
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (155 : ℕ) + 48 = 203 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win18.o4: S=110, D=150, w=46, t=46, u=18, g=18, A=122
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 398, 415, 431, 446, 460, 473, 485, 496, 506, 515, 523, 530, 536, 541, 545, 548, 550]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543]
private theorem hMF_o4 : cFastB 46 46 18 196 46 46 = 551 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 551 = 23 := by decide +kernel
private theorem hML_o4 : buildCMid 46 46 18 196 (nmin (150 + 1) 46) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 18 551 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 150 46 46 18 = (70528, 6073122, 2055876) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 110 46 46 18 80 71 0 = 562105 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 110 46 46 18 71 0 562105 = 2269169 := by decide +kernel
private theorem hTR_o4 : triRankFastB 110 150 46 46 18 = 2269169 := by
  apply triRankFastB_of_chunk
  rw [show 150 + 1 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  exact hTR_o4_1
private theorem hPK_o4_0 : pluckerChunk 150 46 46 18 196 18 23 cML_o4 rIL_o4 551 40 202 0 0 = (680693, 14999459) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 150 46 46 18 196 18 23 cML_o4 rIL_o4 551 40 162 680693 14999459 = (2623864, 87680491) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 150 46 46 18 196 18 23 cML_o4 rIL_o4 551 40 122 2623864 87680491 = (3732324, 171490991) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 150 46 46 18 196 18 23 cML_o4 rIL_o4 551 40 82 3732324 171490991 = (3997270, 200736434) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 150 46 46 18 196 18 23 cML_o4 rIL_o4 551 40 42 3997270 200736434 = (3997270, 200736434) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 150 46 46 18 196 18 23 cML_o4 rIL_o4 551 40 2 3997270 200736434 = (3997270, 200736434) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 150 46 46 18 196 18 23 cML_o4 rIL_o4 551 2 0 3997270 200736434 = (3997270, 200736434) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 150 46 46 18 196 18 = (3997270, 200736434) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 46 + 196 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  exact hPK_o4_6

-- Row win18.o5: S=110, D=150, w=46, t=46, u=18, g=20, A=122
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 398, 415, 431, 446, 460, 473, 485, 496, 506, 515, 523, 530, 536, 541, 545, 548, 550]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526]
private theorem hMF_o5 : cFastB 46 46 18 196 46 46 = 551 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 551 = 23 := by decide +kernel
private theorem hML_o5 : buildCMid 46 46 18 196 (nmin (150 + 1) 46) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 20 551 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 150 46 46 18 = (70528, 6073122, 2055876) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 110 46 46 18 80 71 0 = 562105 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 110 46 46 18 71 0 562105 = 2269169 := by decide +kernel
private theorem hTR_o5 : triRankFastB 110 150 46 46 18 = 2269169 := by
  apply triRankFastB_of_chunk
  rw [show 150 + 1 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  exact hTR_o5_1
private theorem hPK_o5_0 : pluckerChunk 150 46 46 18 196 20 23 cML_o5 rIL_o5 551 40 202 0 0 = (668799, 16075653) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 150 46 46 18 196 20 23 cML_o5 rIL_o5 551 40 162 668799 16075653 = (2566476, 90994553) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 150 46 46 18 196 20 23 cML_o5 rIL_o5 551 40 122 2566476 90994553 = (3627976, 173436973) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 150 46 46 18 196 20 23 cML_o5 rIL_o5 551 40 82 3627976 173436973 = (3858109, 199208854) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 150 46 46 18 196 20 23 cML_o5 rIL_o5 551 40 42 3858109 199208854 = (3858109, 199208854) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 150 46 46 18 196 20 23 cML_o5 rIL_o5 551 40 2 3858109 199208854 = (3858109, 199208854) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 150 46 46 18 196 20 23 cML_o5 rIL_o5 551 2 0 3858109 199208854 = (3858109, 199208854) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 150 46 46 18 196 20 = (3858109, 199208854) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 46 + 196 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  exact hPK_o5_6

private theorem oneBudget2 (h : ℕ) (hl : 3201 ≤ h) (hu : h ≤ 3300) :
    asymSurplus ⟨110, 150, 46, 46, 18, 20, 122⟩ 18 h := by
  have ht := (triStatsFast_eq 150 46 46 18).symm.trans hTS_o4
  have hr := (triRankFastB_eq 110 150 46 46 18).symm.trans hTR_o4
  have hp := (pluckerUGFast_eq 150 46 46 18 196 18 (by decide) (by decide +kernel)).symm.trans hPK_o4
  have hq := (pluckerUGFast_eq 150 46 46 18 196 20 (by decide) (by decide +kernel)).symm.trans hPK_o5
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (150 : ℕ) + 46 = 196 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win19.o6: S=130, D=178, w=52, t=52, u=19, g=19, A=144
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 470, 490, 509, 527, 544, 560, 575, 589, 602, 614, 625, 635, 644, 652, 659, 665, 670, 674, 677, 679]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655]
private theorem hMF_o6 : cFastB 52 52 19 230 52 52 = 680 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 680 = 26 := by decide +kernel
private theorem hML_o6 : buildCMid 52 52 19 230 (nmin (178 + 1) 52) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 19 680 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 178 52 52 19 = (104040, 10568050, 3401870) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 130 52 52 19 80 99 0 = 541796 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 130 52 52 19 80 19 541796 = 3809915 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 130 52 52 19 19 0 3809915 = 3964860 := by decide +kernel
private theorem hTR_o6 : triRankFastB 130 178 52 52 19 = 3964860 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 178 52 52 19 230 19 26 cML_o6 rIL_o6 680 40 242 0 0 = (841701, 19375704) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 178 52 52 19 230 19 26 cML_o6 rIL_o6 680 40 202 841701 19375704 = (3864134, 126303012) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 178 52 52 19 230 19 26 cML_o6 rIL_o6 680 40 162 3864134 126303012 = (6024534, 282624012) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 178 52 52 19 230 19 26 cML_o6 rIL_o6 680 40 122 6024534 282624012 = (7096934, 401792760) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 178 52 52 19 230 19 26 cML_o6 rIL_o6 680 40 82 7096934 401792760 = (7244239, 423103807) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 178 52 52 19 230 19 26 cML_o6 rIL_o6 680 40 42 7244239 423103807 = (7244239, 423103807) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 178 52 52 19 230 19 26 cML_o6 rIL_o6 680 40 2 7244239 423103807 = (7244239, 423103807) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 178 52 52 19 230 19 26 cML_o6 rIL_o6 680 2 0 7244239 423103807 = (7244239, 423103807) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 178 52 52 19 230 19 = (7244239, 423103807) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 52 + 230 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7

-- Row win19.o7: S=130, D=178, w=52, t=52, u=19, g=28, A=144
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 470, 490, 509, 527, 544, 560, 575, 589, 602, 614, 625, 635, 644, 652, 659, 665, 670, 674, 677, 679]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 674]
private theorem hMF_o7 : cFastB 52 52 19 230 52 52 = 680 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 680 = 26 := by decide +kernel
private theorem hML_o7 : buildCMid 52 52 19 230 (nmin (178 + 1) 52) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 28 680 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 178 52 52 19 = (104040, 10568050, 3401870) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 130 52 52 19 80 99 0 = 541796 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 130 52 52 19 80 19 541796 = 3809915 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 130 52 52 19 19 0 3809915 = 3964860 := by decide +kernel
private theorem hTR_o7 : triRankFastB 130 178 52 52 19 = 3964860 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 178 52 52 19 230 28 26 cML_o7 rIL_o7 680 40 242 0 0 = (788151, 25238862) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 178 52 52 19 230 28 26 cML_o7 rIL_o7 680 40 202 788151 25238862 = (3573845, 149363748) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 178 52 52 19 230 28 26 cML_o7 rIL_o7 680 40 162 3573845 149363748 = (5479685, 304866268) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 178 52 52 19 230 28 26 cML_o7 rIL_o7 680 40 122 5479685 304866268 = (6298150, 402929312) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 178 52 52 19 230 28 26 cML_o7 rIL_o7 680 40 82 6298150 402929312 = (6349070, 410718536) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 178 52 52 19 230 28 26 cML_o7 rIL_o7 680 40 42 6349070 410718536 = (6349070, 410718536) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 178 52 52 19 230 28 26 cML_o7 rIL_o7 680 40 2 6349070 410718536 = (6349070, 410718536) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 178 52 52 19 230 28 26 cML_o7 rIL_o7 680 2 0 6349070 410718536 = (6349070, 410718536) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 178 52 52 19 230 28 = (6349070, 410718536) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 52 + 230 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  exact hPK_o7_7

private theorem oneBudget3 (h : ℕ) (hl : 3301 ≤ h) (hu : h ≤ 3375) :
    asymSurplus ⟨130, 178, 52, 52, 19, 28, 144⟩ 19 h := by
  have ht := (triStatsFast_eq 178 52 52 19).symm.trans hTS_o6
  have hr := (triRankFastB_eq 130 178 52 52 19).symm.trans hTR_o6
  have hp := (pluckerUGFast_eq 178 52 52 19 230 19 (by decide) (by decide +kernel)).symm.trans hPK_o6
  have hq := (pluckerUGFast_eq 178 52 52 19 230 28 (by decide) (by decide +kernel)).symm.trans hPK_o7
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (178 : ℕ) + 52 = 230 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win20.o8: S=128, D=175, w=52, t=52, u=19, g=19, A=144
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 470, 490, 509, 527, 544, 560, 575, 589, 602, 614, 625, 635, 644, 652, 659, 665, 670, 674, 677, 679]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655]
private theorem hMF_o8 : cFastB 52 52 19 227 52 52 = 680 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 680 = 26 := by decide +kernel
private theorem hML_o8 : buildCMid 52 52 19 227 (nmin (175 + 1) 52) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 19 680 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 175 52 52 19 = (102000, 10206970, 3333440) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 128 52 52 19 80 96 0 = 564133 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 128 52 52 19 80 16 564133 = 3728821 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 128 52 52 19 16 0 3728821 = 3824089 := by decide +kernel
private theorem hTR_o8 : triRankFastB 128 175 52 52 19 = 3824089 := by
  apply triRankFastB_of_chunk
  rw [show 175 + 1 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 175 52 52 19 227 19 26 cML_o8 rIL_o8 680 40 239 0 0 = (823851, 18965637) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 175 52 52 19 227 19 26 cML_o8 rIL_o8 680 40 199 823851 18965637 = (3769364, 123131424) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 175 52 52 19 227 19 26 cML_o8 rIL_o8 680 40 159 3769364 123131424 = (5848164, 273448824) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 175 52 52 19 227 19 26 cML_o8 rIL_o8 680 40 119 5848164 273448824 = (6838980, 383351081) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 175 52 52 19 227 19 26 cML_o8 rIL_o8 680 40 79 6838980 383351081 = (6949699, 399315749) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 175 52 52 19 227 19 26 cML_o8 rIL_o8 680 40 39 6949699 399315749 = (6949699, 399315749) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 175 52 52 19 227 19 26 cML_o8 rIL_o8 680 39 0 6949699 399315749 = (6949699, 399315749) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 175 52 52 19 227 19 = (6949699, 399315749) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 52 + 227 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  exact hPK_o8_6

-- Row win20.o9: S=128, D=175, w=52, t=52, u=19, g=28, A=144
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 470, 490, 509, 527, 544, 560, 575, 589, 602, 614, 625, 635, 644, 652, 659, 665, 670, 674, 677, 679]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 674]
private theorem hMF_o9 : cFastB 52 52 19 227 52 52 = 680 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 680 = 26 := by decide +kernel
private theorem hML_o9 : buildCMid 52 52 19 227 (nmin (175 + 1) 52) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 28 680 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 175 52 52 19 = (102000, 10206970, 3333440) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 128 52 52 19 80 96 0 = 564133 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 128 52 52 19 80 16 564133 = 3728821 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 128 52 52 19 16 0 3728821 = 3824089 := by decide +kernel
private theorem hTR_o9 : triRankFastB 128 175 52 52 19 = 3824089 := by
  apply triRankFastB_of_chunk
  rw [show 175 + 1 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 175 52 52 19 227 28 26 cML_o9 rIL_o9 680 40 239 0 0 = (770301, 24668145) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 175 52 52 19 227 28 26 cML_o9 rIL_o9 680 40 199 770301 24668145 = (3479075, 145321293) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 175 52 52 19 227 28 26 cML_o9 rIL_o9 680 40 159 3479075 145321293 = (5303315, 294056533) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 175 52 52 19 227 28 26 cML_o9 rIL_o9 680 40 119 5303315 294056533 = (6041340, 382238350) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 175 52 52 19 227 28 26 cML_o9 rIL_o9 680 40 79 6041340 382238350 = (6073622, 387171957) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 175 52 52 19 227 28 26 cML_o9 rIL_o9 680 40 39 6073622 387171957 = (6073622, 387171957) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 175 52 52 19 227 28 26 cML_o9 rIL_o9 680 39 0 6073622 387171957 = (6073622, 387171957) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 175 52 52 19 227 28 = (6073622, 387171957) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 52 + 227 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  exact hPK_o9_6

private theorem oneBudget4 (h : ℕ) (hl : 3376 ≤ h) (hu : h ≤ 3549) :
    asymSurplus ⟨128, 175, 52, 52, 19, 28, 144⟩ 19 h := by
  have ht := (triStatsFast_eq 175 52 52 19).symm.trans hTS_o8
  have hr := (triRankFastB_eq 128 175 52 52 19).symm.trans hTR_o8
  have hp := (pluckerUGFast_eq 175 52 52 19 227 19 (by decide) (by decide +kernel)).symm.trans hPK_o8
  have hq := (pluckerUGFast_eq 175 52 52 19 227 28 (by decide) (by decide +kernel)).symm.trans hPK_o9
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (175 : ℕ) + 52 = 227 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win23.o10: S=127, D=173, w=52, t=52, u=19, g=19, A=149
private def cML_o10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 470, 490, 509, 527, 544, 560, 575, 589, 602, 614, 625, 635, 644, 652, 659, 665, 670, 674, 677, 679]
private def rIL_o10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655]
private theorem hMF_o10 : cFastB 52 52 19 225 52 52 = 680 := by decide +kernel
private theorem hsB_o10 : Nat.sqrt 680 = 26 := by decide +kernel
private theorem hML_o10 : buildCMid 52 52 19 225 (nmin (173 + 1) 52) 0 = cML_o10 := by decide +kernel
private theorem hRL_o10 : buildRInf 19 680 200 1 = rIL_o10 := by decide +kernel
private theorem hTS_o10 : triStatsFast 173 52 52 19 = (100640, 9969650, 3287820) := by decide +kernel
private theorem hTR_o10_0 : triRankChunk 127 52 52 19 80 94 0 = 587066 := by decide +kernel
private theorem hTR_o10_1 : triRankChunk 127 52 52 19 80 14 587066 = 3689051 := by decide +kernel
private theorem hTR_o10_2 : triRankChunk 127 52 52 19 14 0 3689051 = 3754711 := by decide +kernel
private theorem hTR_o10 : triRankFastB 127 173 52 52 19 = 3754711 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o10_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o10_1]
  exact hTR_o10_2
private theorem hPK_o10_0 : pluckerChunk 173 52 52 19 225 19 26 cML_o10 rIL_o10 680 40 237 0 0 = (811951, 18692259) := by decide +kernel
private theorem hPK_o10_1 : pluckerChunk 173 52 52 19 225 19 26 cML_o10 rIL_o10 680 40 197 811951 18692259 = (3706184, 121017032) := by decide +kernel
private theorem hPK_o10_2 : pluckerChunk 173 52 52 19 225 19 26 cML_o10 rIL_o10 680 40 157 3706184 121017032 = (5730584, 267332032) := by decide +kernel
private theorem hPK_o10_3 : pluckerChunk 173 52 52 19 225 19 26 cML_o10 rIL_o10 680 40 117 5730584 267332032 = (6667065, 371062883) := by decide +kernel
private theorem hPK_o10_4 : pluckerChunk 173 52 52 19 225 19 26 cML_o10 rIL_o10 680 40 77 6667065 371062883 = (6756739, 383968177) := by decide +kernel
private theorem hPK_o10_5 : pluckerChunk 173 52 52 19 225 19 26 cML_o10 rIL_o10 680 40 37 6756739 383968177 = (6756739, 383968177) := by decide +kernel
private theorem hPK_o10_6 : pluckerChunk 173 52 52 19 225 19 26 cML_o10 rIL_o10 680 37 0 6756739 383968177 = (6756739, 383968177) := by decide +kernel
private theorem hPK_o10 : pluckerUGFast 173 52 52 19 225 19 = (6756739, 383968177) := by
  apply pluckerUGFast_of_chunk hMF_o10 hsB_o10 hML_o10 hRL_o10
  rw [show 52 + 225 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o10_0]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o10_1]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o10_2]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o10_3]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o10_4]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o10_5]
  exact hPK_o10_6

-- Row win23.o11: S=127, D=173, w=52, t=52, u=19, g=29, A=149
private def cML_o11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 470, 490, 509, 527, 544, 560, 575, 589, 602, 614, 625, 635, 644, 652, 659, 665, 670, 674, 677, 679]
private def rIL_o11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675]
private theorem hMF_o11 : cFastB 52 52 19 225 52 52 = 680 := by decide +kernel
private theorem hsB_o11 : Nat.sqrt 680 = 26 := by decide +kernel
private theorem hML_o11 : buildCMid 52 52 19 225 (nmin (173 + 1) 52) 0 = cML_o11 := by decide +kernel
private theorem hRL_o11 : buildRInf 29 680 200 1 = rIL_o11 := by decide +kernel
private theorem hTS_o11 : triStatsFast 173 52 52 19 = (100640, 9969650, 3287820) := by decide +kernel
private theorem hTR_o11_0 : triRankChunk 127 52 52 19 80 94 0 = 587066 := by decide +kernel
private theorem hTR_o11_1 : triRankChunk 127 52 52 19 80 14 587066 = 3689051 := by decide +kernel
private theorem hTR_o11_2 : triRankChunk 127 52 52 19 14 0 3689051 = 3754711 := by decide +kernel
private theorem hTR_o11 : triRankFastB 127 173 52 52 19 = 3754711 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o11_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o11_1]
  exact hTR_o11_2
private theorem hPK_o11_0 : pluckerChunk 173 52 52 19 225 29 26 cML_o11 rIL_o11 680 40 237 0 0 = (752451, 24849879) := by decide +kernel
private theorem hPK_o11_1 : pluckerChunk 173 52 52 19 225 29 26 cML_o11 rIL_o11 680 40 197 752451 24849879 = (3384278, 144664682) := by decide +kernel
private theorem hPK_o11_2 : pluckerChunk 173 52 52 19 225 29 26 cML_o11 rIL_o11 680 40 157 3384278 144664682 = (5126878, 288374882) := by decide +kernel
private theorem hPK_o11_3 : pluckerChunk 173 52 52 19 225 29 26 cML_o11 rIL_o11 680 40 117 5126878 288374882 = (5785574, 367481788) := by decide +kernel
private theorem hPK_o11_4 : pluckerChunk 173 52 52 19 225 29 26 cML_o11 rIL_o11 680 40 77 5785574 367481788 = (5804173, 370343089) := by decide +kernel
private theorem hPK_o11_5 : pluckerChunk 173 52 52 19 225 29 26 cML_o11 rIL_o11 680 40 37 5804173 370343089 = (5804173, 370343089) := by decide +kernel
private theorem hPK_o11_6 : pluckerChunk 173 52 52 19 225 29 26 cML_o11 rIL_o11 680 37 0 5804173 370343089 = (5804173, 370343089) := by decide +kernel
private theorem hPK_o11 : pluckerUGFast 173 52 52 19 225 29 = (5804173, 370343089) := by
  apply pluckerUGFast_of_chunk hMF_o11 hsB_o11 hML_o11 hRL_o11
  rw [show 52 + 225 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o11_0]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o11_1]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o11_2]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o11_3]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o11_4]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o11_5]
  exact hPK_o11_6

private theorem oneBudget5 (h : ℕ) (hl : 3550 ≤ h) (hu : h ≤ 3569) :
    asymSurplus ⟨127, 173, 52, 52, 19, 29, 149⟩ 19 h := by
  have ht := (triStatsFast_eq 173 52 52 19).symm.trans hTS_o10
  have hr := (triRankFastB_eq 127 173 52 52 19).symm.trans hTR_o10
  have hp := (pluckerUGFast_eq 173 52 52 19 225 19 (by decide) (by decide +kernel)).symm.trans hPK_o10
  have hq := (pluckerUGFast_eq 173 52 52 19 225 29 (by decide) (by decide +kernel)).symm.trans hPK_o11
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (173 : ℕ) + 52 = 225 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win24.o12: S=127, D=174, w=52, t=52, u=19, g=19, A=144
private def cML_o12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 470, 490, 509, 527, 544, 560, 575, 589, 602, 614, 625, 635, 644, 652, 659, 665, 670, 674, 677, 679]
private def rIL_o12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655]
private theorem hMF_o12 : cFastB 52 52 19 226 52 52 = 680 := by decide +kernel
private theorem hsB_o12 : Nat.sqrt 680 = 26 := by decide +kernel
private theorem hML_o12 : buildCMid 52 52 19 226 (nmin (174 + 1) 52) 0 = cML_o12 := by decide +kernel
private theorem hRL_o12 : buildRInf 19 680 200 1 = rIL_o12 := by decide +kernel
private theorem hTS_o12 : triStatsFast 174 52 52 19 = (101320, 10087970, 3310630) := by decide +kernel
private theorem hTR_o12_0 : triRankChunk 127 52 52 19 80 95 0 = 564133 := by decide +kernel
private theorem hTR_o12_1 : triRankChunk 127 52 52 19 80 15 564133 = 3675509 := by decide +kernel
private theorem hTR_o12_2 : triRankChunk 127 52 52 19 15 0 3675509 = 3754729 := by decide +kernel
private theorem hTR_o12 : triRankFastB 127 174 52 52 19 = 3754729 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o12_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o12_1]
  exact hTR_o12_2
private theorem hPK_o12_0 : pluckerChunk 174 52 52 19 226 19 26 cML_o12 rIL_o12 680 40 238 0 0 = (817901, 18828948) := by decide +kernel
private theorem hPK_o12_1 : pluckerChunk 174 52 52 19 226 19 26 cML_o12 rIL_o12 680 40 198 817901 18828948 = (3737774, 122074228) := by decide +kernel
private theorem hPK_o12_2 : pluckerChunk 174 52 52 19 226 19 26 cML_o12 rIL_o12 680 40 158 3737774 122074228 = (5789374, 270390428) := by decide +kernel
private theorem hPK_o12_3 : pluckerChunk 174 52 52 19 226 19 26 cML_o12 rIL_o12 680 40 118 5789374 270390428 = (6753013, 377205852) := by decide +kernel
private theorem hPK_o12_4 : pluckerChunk 174 52 52 19 226 19 26 cML_o12 rIL_o12 680 40 78 6753013 377205852 = (6852879, 391591303) := by decide +kernel
private theorem hPK_o12_5 : pluckerChunk 174 52 52 19 226 19 26 cML_o12 rIL_o12 680 40 38 6852879 391591303 = (6852879, 391591303) := by decide +kernel
private theorem hPK_o12_6 : pluckerChunk 174 52 52 19 226 19 26 cML_o12 rIL_o12 680 38 0 6852879 391591303 = (6852879, 391591303) := by decide +kernel
private theorem hPK_o12 : pluckerUGFast 174 52 52 19 226 19 = (6852879, 391591303) := by
  apply pluckerUGFast_of_chunk hMF_o12 hsB_o12 hML_o12 hRL_o12
  rw [show 52 + 226 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o12_0]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o12_1]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o12_2]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o12_3]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o12_4]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o12_5]
  exact hPK_o12_6

-- Row win24.o13: S=127, D=174, w=52, t=52, u=19, g=28, A=144
private def cML_o13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 470, 490, 509, 527, 544, 560, 575, 589, 602, 614, 625, 635, 644, 652, 659, 665, 670, 674, 677, 679]
private def rIL_o13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 674]
private theorem hMF_o13 : cFastB 52 52 19 226 52 52 = 680 := by decide +kernel
private theorem hsB_o13 : Nat.sqrt 680 = 26 := by decide +kernel
private theorem hML_o13 : buildCMid 52 52 19 226 (nmin (174 + 1) 52) 0 = cML_o13 := by decide +kernel
private theorem hRL_o13 : buildRInf 28 680 200 1 = rIL_o13 := by decide +kernel
private theorem hTS_o13 : triStatsFast 174 52 52 19 = (101320, 10087970, 3310630) := by decide +kernel
private theorem hTR_o13_0 : triRankChunk 127 52 52 19 80 95 0 = 564133 := by decide +kernel
private theorem hTR_o13_1 : triRankChunk 127 52 52 19 80 15 564133 = 3675509 := by decide +kernel
private theorem hTR_o13_2 : triRankChunk 127 52 52 19 15 0 3675509 = 3754729 := by decide +kernel
private theorem hTR_o13 : triRankFastB 127 174 52 52 19 = 3754729 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o13_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o13_1]
  exact hTR_o13_2
private theorem hPK_o13_0 : pluckerChunk 174 52 52 19 226 28 26 cML_o13 rIL_o13 680 40 238 0 0 = (764351, 24477906) := by decide +kernel
private theorem hPK_o13_1 : pluckerChunk 174 52 52 19 226 28 26 cML_o13 rIL_o13 680 40 198 764351 24477906 = (3447485, 143973808) := by decide +kernel
private theorem hPK_o13_2 : pluckerChunk 174 52 52 19 226 28 26 cML_o13 rIL_o13 680 40 158 3447485 143973808 = (5244525, 290453288) := by decide +kernel
private theorem hPK_o13_3 : pluckerChunk 174 52 52 19 226 28 26 cML_o13 rIL_o13 680 40 118 5244525 290453288 = (5955966, 375371492) := by decide +kernel
private theorem hPK_o13_4 : pluckerChunk 174 52 52 19 226 28 26 cML_o13 rIL_o13 680 40 78 5955966 375371492 = (5983166, 379528004) := by decide +kernel
private theorem hPK_o13_5 : pluckerChunk 174 52 52 19 226 28 26 cML_o13 rIL_o13 680 40 38 5983166 379528004 = (5983166, 379528004) := by decide +kernel
private theorem hPK_o13_6 : pluckerChunk 174 52 52 19 226 28 26 cML_o13 rIL_o13 680 38 0 5983166 379528004 = (5983166, 379528004) := by decide +kernel
private theorem hPK_o13 : pluckerUGFast 174 52 52 19 226 28 = (5983166, 379528004) := by
  apply pluckerUGFast_of_chunk hMF_o13 hsB_o13 hML_o13 hRL_o13
  rw [show 52 + 226 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o13_0]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o13_1]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o13_2]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o13_3]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o13_4]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o13_5]
  exact hPK_o13_6

private theorem oneBudget6 (h : ℕ) (hl : 3570 ≤ h) (hu : h ≤ 3600) :
    asymSurplus ⟨127, 174, 52, 52, 19, 28, 144⟩ 19 h := by
  have ht := (triStatsFast_eq 174 52 52 19).symm.trans hTS_o12
  have hr := (triRankFastB_eq 127 174 52 52 19).symm.trans hTR_o12
  have hp := (pluckerUGFast_eq 174 52 52 19 226 19 (by decide) (by decide +kernel)).symm.trans hPK_o12
  have hq := (pluckerUGFast_eq 174 52 52 19 226 28 (by decide) (by decide +kernel)).symm.trans hPK_o13
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (174 : ℕ) + 52 = 226 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

theorem budget21 (i : Fin 25) {h : ℕ} (hlo : (win i).lo ≤ h) (hhi : h ≤ (win i).hi) :
    0 < h ∧ asymSurplus (qRow21 (win i).hi) (qRow21 (win i).hi).u h := by
  have hmin : ∀ j, 1058 ≤ (win j).lo := by intro j; fin_cases j <;> decide
  have h1 := (hmin i).trans hlo
  refine ⟨by omega, ?_⟩
  fin_cases i
  · exact oneBudget0 h ((by decide : 1058 ≤ (win 0).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1058 ≤ (win 1).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1058 ≤ (win 2).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1058 ≤ (win 3).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1058 ≤ (win 4).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1058 ≤ (win 5).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1058 ≤ (win 6).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1058 ≤ (win 7).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1058 ≤ (win 8).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1058 ≤ (win 9).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1058 ≤ (win 10).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1058 ≤ (win 11).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget0 h ((by decide : 1058 ≤ (win 12).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget1 h ((by decide : 2551 ≤ (win 13).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget1 h ((by decide : 2551 ≤ (win 14).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget1 h ((by decide : 2551 ≤ (win 15).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget1 h ((by decide : 2551 ≤ (win 16).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget1 h ((by decide : 2551 ≤ (win 17).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget2 h ((by decide : 3201 ≤ (win 18).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget3 h ((by decide : 3301 ≤ (win 19).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget4 h ((by decide : 3376 ≤ (win 20).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget4 h ((by decide : 3376 ≤ (win 21).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget4 h ((by decide : 3376 ≤ (win 22).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget5 h ((by decide : 3550 ≤ (win 23).lo).trans hlo) (hhi.trans (by decide))
  · exact oneBudget6 h ((by decide : 3570 ≤ (win 24).lo).trans hlo) (hhi.trans (by decide))


-- Row win0.o14: S=82, D=112, w=35, t=35, u=16, g=0, A=97
private def cML_o14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 220, 235, 249, 262, 274, 285, 295, 304, 312, 319, 325, 330, 334, 337, 339]
private def rIL_o14 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324]
private theorem hMF_o14 : cFastB 35 35 16 147 35 35 = 340 := by decide +kernel
private theorem hsB_o14 : Nat.sqrt 340 = 18 := by decide +kernel
private theorem hML_o14 : buildCMid 35 35 16 147 (nmin (112 + 1) 35) 0 = cML_o14 := by decide +kernel
private theorem hRL_o14 : buildRInf 0 340 200 1 = rIL_o14 := by decide +kernel
private theorem hTS_o14 : triStatsFast 112 35 35 16 = (32470, 2092700, 730592) := by decide +kernel
private theorem hTR_o14_0 : triRankChunk 82 35 35 16 80 33 0 = 464598 := by decide +kernel
private theorem hTR_o14_1 : triRankChunk 82 35 35 16 33 0 464598 = 776233 := by decide +kernel
private theorem hTR_o14 : triRankFastB 82 112 35 35 16 = 776233 := by
  apply triRankFastB_of_chunk
  rw [show 112 + 1 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_o14_0]
  exact hTR_o14_1
private theorem hPK_o14_0 : pluckerChunk 112 35 35 16 147 0 18 cML_o14 rIL_o14 340 40 142 0 0 = (544569, 2269394) := by decide +kernel
private theorem hPK_o14_1 : pluckerChunk 112 35 35 16 147 0 18 cML_o14 rIL_o14 340 40 102 544569 2269394 = (1554351, 22334145) := by decide +kernel
private theorem hPK_o14_2 : pluckerChunk 112 35 35 16 147 0 18 cML_o14 rIL_o14 340 40 62 1554351 22334145 = (2038601, 49407344) := by decide +kernel
private theorem hPK_o14_3 : pluckerChunk 112 35 35 16 147 0 18 cML_o14 rIL_o14 340 40 22 2038601 49407344 = (2092606, 54087107) := by decide +kernel
private theorem hPK_o14_4 : pluckerChunk 112 35 35 16 147 0 18 cML_o14 rIL_o14 340 22 0 2092606 54087107 = (2092606, 54087107) := by decide +kernel
private theorem hPK_o14 : pluckerUGFast 112 35 35 16 147 0 = (2092606, 54087107) := by
  apply pluckerUGFast_of_chunk hMF_o14 hsB_o14 hML_o14 hRL_o14
  rw [show 35 + 147 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o14_0]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o14_1]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o14_2]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o14_3]
  exact hPK_o14_4

-- Row win0.o15: S=82, D=112, w=35, t=35, u=16, g=24, A=97
private def cML_o15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 220, 235, 249, 262, 274, 285, 295, 304, 312, 319, 325, 330, 334, 337, 339]
private def rIL_o15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331]
private theorem hMF_o15 : cFastB 35 35 16 147 35 35 = 340 := by decide +kernel
private theorem hsB_o15 : Nat.sqrt 340 = 18 := by decide +kernel
private theorem hML_o15 : buildCMid 35 35 16 147 (nmin (112 + 1) 35) 0 = cML_o15 := by decide +kernel
private theorem hRL_o15 : buildRInf 24 340 200 1 = rIL_o15 := by decide +kernel
private theorem hTS_o15 : triStatsFast 112 35 35 16 = (32470, 2092700, 730592) := by decide +kernel
private theorem hTR_o15_0 : triRankChunk 82 35 35 16 80 33 0 = 464598 := by decide +kernel
private theorem hTR_o15_1 : triRankChunk 82 35 35 16 33 0 464598 = 776233 := by decide +kernel
private theorem hTR_o15 : triRankFastB 82 112 35 35 16 = 776233 := by
  apply triRankFastB_of_chunk
  rw [show 112 + 1 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_o15_0]
  exact hTR_o15_1
private theorem hPK_o15_0 : pluckerChunk 112 35 35 16 147 24 18 cML_o15 rIL_o15 340 40 142 0 0 = (404395, 11541489) := by decide +kernel
private theorem hPK_o15_1 : pluckerChunk 112 35 35 16 147 24 18 cML_o15 rIL_o15 340 40 102 404395 11541489 = (978155, 40533329) := by decide +kernel
private theorem hPK_o15_2 : pluckerChunk 112 35 35 16 147 24 18 cML_o15 rIL_o15 340 40 62 978155 40533329 = (1066116, 47808432) := by decide +kernel
private theorem hPK_o15_3 : pluckerChunk 112 35 35 16 147 24 18 cML_o15 rIL_o15 340 40 22 1066116 47808432 = (1066116, 47808432) := by decide +kernel
private theorem hPK_o15_4 : pluckerChunk 112 35 35 16 147 24 18 cML_o15 rIL_o15 340 22 0 1066116 47808432 = (1066116, 47808432) := by decide +kernel
private theorem hPK_o15 : pluckerUGFast 112 35 35 16 147 24 = (1066116, 47808432) := by
  apply pluckerUGFast_of_chunk hMF_o15 hsB_o15 hML_o15 hRL_o15
  rw [show 35 + 147 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o15_0]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o15_1]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o15_2]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o15_3]
  exact hPK_o15_4

private theorem oneBudget7 (h : ℕ) (hl : 1058 ≤ h) (hu : h ≤ 1200) :
    asymSurplus ⟨82, 112, 35, 35, 16, 24, 97⟩ 0 h := by
  have ht := (triStatsFast_eq 112 35 35 16).symm.trans hTS_o14
  have hr := (triRankFastB_eq 82 112 35 35 16).symm.trans hTR_o14
  have hp := (pluckerUGFast_eq 112 35 35 16 147 0 (by decide) (by decide +kernel)).symm.trans hPK_o14
  have hq := (pluckerUGFast_eq 112 35 35 16 147 24 (by decide) (by decide +kernel)).symm.trans hPK_o15
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (112 : ℕ) + 35 = 147 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win1.o16: S=83, D=113, w=35, t=35, u=16, g=1, A=83
private def cML_o16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 220, 235, 249, 262, 274, 285, 295, 304, 312, 319, 325, 330, 334, 337, 339]
private def rIL_o16 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339]
private theorem hMF_o16 : cFastB 35 35 16 148 35 35 = 340 := by decide +kernel
private theorem hsB_o16 : Nat.sqrt 340 = 18 := by decide +kernel
private theorem hML_o16 : buildCMid 35 35 16 148 (nmin (113 + 1) 35) 0 = cML_o16 := by decide +kernel
private theorem hRL_o16 : buildRInf 1 340 200 1 = rIL_o16 := by decide +kernel
private theorem hTS_o16 : triStatsFast 113 35 35 16 = (32810, 2131120, 738446) := by decide +kernel
private theorem hTR_o16_0 : triRankChunk 83 35 35 16 80 34 0 = 464744 := by decide +kernel
private theorem hTR_o16_1 : triRankChunk 83 35 35 16 34 0 464744 = 798503 := by decide +kernel
private theorem hTR_o16 : triRankFastB 83 113 35 35 16 = 798503 := by
  apply triRankFastB_of_chunk
  rw [show 113 + 1 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o16_0]
  exact hTR_o16_1
private theorem hPK_o16_0 : pluckerChunk 113 35 35 16 148 1 18 cML_o16 rIL_o16 340 40 143 0 0 = (544365, 2830143) := by decide +kernel
private theorem hPK_o16_1 : pluckerChunk 113 35 35 16 148 1 18 cML_o16 rIL_o16 340 40 103 544365 2830143 = (1536477, 24687735) := by decide +kernel
private theorem hPK_o16_2 : pluckerChunk 113 35 35 16 148 1 18 cML_o16 rIL_o16 340 40 63 1536477 24687735 = (1997703, 51648794) := by decide +kernel
private theorem hPK_o16_3 : pluckerChunk 113 35 35 16 148 1 18 cML_o16 rIL_o16 340 40 23 1997703 51648794 = (2042618, 55644316) := by decide +kernel
private theorem hPK_o16_4 : pluckerChunk 113 35 35 16 148 1 18 cML_o16 rIL_o16 340 23 0 2042618 55644316 = (2042618, 55644316) := by decide +kernel
private theorem hPK_o16 : pluckerUGFast 113 35 35 16 148 1 = (2042618, 55644316) := by
  apply pluckerUGFast_of_chunk hMF_o16 hsB_o16 hML_o16 hRL_o16
  rw [show 35 + 148 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o16_0]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o16_1]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o16_2]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o16_3]
  exact hPK_o16_4

-- Row win1.o17: S=83, D=113, w=35, t=35, u=16, g=20, A=83
private def cML_o17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 220, 235, 249, 262, 274, 285, 295, 304, 312, 319, 325, 330, 334, 337, 339]
private def rIL_o17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331]
private theorem hMF_o17 : cFastB 35 35 16 148 35 35 = 340 := by decide +kernel
private theorem hsB_o17 : Nat.sqrt 340 = 18 := by decide +kernel
private theorem hML_o17 : buildCMid 35 35 16 148 (nmin (113 + 1) 35) 0 = cML_o17 := by decide +kernel
private theorem hRL_o17 : buildRInf 20 340 200 1 = rIL_o17 := by decide +kernel
private theorem hTS_o17 : triStatsFast 113 35 35 16 = (32810, 2131120, 738446) := by decide +kernel
private theorem hTR_o17_0 : triRankChunk 83 35 35 16 80 34 0 = 464744 := by decide +kernel
private theorem hTR_o17_1 : triRankChunk 83 35 35 16 34 0 464744 = 798503 := by decide +kernel
private theorem hTR_o17 : triRankFastB 83 113 35 35 16 = 798503 := by
  apply triRankFastB_of_chunk
  rw [show 113 + 1 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o17_0]
  exact hTR_o17_1
private theorem hPK_o17_0 : pluckerChunk 113 35 35 16 148 20 18 cML_o17 rIL_o17 340 40 143 0 0 = (433126, 10628001) := by decide +kernel
private theorem hPK_o17_1 : pluckerChunk 113 35 35 16 148 20 18 cML_o17 rIL_o17 340 40 103 433126 10628001 = (1074886, 40678001) := by decide +kernel
private theorem hPK_o17_2 : pluckerChunk 113 35 35 16 148 20 18 cML_o17 rIL_o17 340 40 63 1074886 40678001 = (1204817, 51078590) := by decide +kernel
private theorem hPK_o17_3 : pluckerChunk 113 35 35 16 148 20 18 cML_o17 rIL_o17 340 40 23 1204817 51078590 = (1204817, 51078590) := by decide +kernel
private theorem hPK_o17_4 : pluckerChunk 113 35 35 16 148 20 18 cML_o17 rIL_o17 340 23 0 1204817 51078590 = (1204817, 51078590) := by decide +kernel
private theorem hPK_o17 : pluckerUGFast 113 35 35 16 148 20 = (1204817, 51078590) := by
  apply pluckerUGFast_of_chunk hMF_o17 hsB_o17 hML_o17 hRL_o17
  rw [show 35 + 148 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o17_0]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o17_1]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o17_2]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o17_3]
  exact hPK_o17_4

private theorem oneBudget8 (h : ℕ) (hl : 1201 ≤ h) (hu : h ≤ 1275) :
    asymSurplus ⟨83, 113, 35, 35, 16, 20, 83⟩ 1 h := by
  have ht := (triStatsFast_eq 113 35 35 16).symm.trans hTS_o16
  have hr := (triRankFastB_eq 83 113 35 35 16).symm.trans hTR_o16
  have hp := (pluckerUGFast_eq 113 35 35 16 148 1 (by decide) (by decide +kernel)).symm.trans hPK_o16
  have hq := (pluckerUGFast_eq 113 35 35 16 148 20 (by decide) (by decide +kernel)).symm.trans hPK_o17
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (113 : ℕ) + 35 = 148 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win2.o18: S=81, D=110, w=35, t=35, u=16, g=1, A=86
private def cML_o18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 220, 235, 249, 262, 274, 285, 295, 304, 312, 319, 325, 330, 334, 337, 339]
private def rIL_o18 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339]
private theorem hMF_o18 : cFastB 35 35 16 145 35 35 = 340 := by decide +kernel
private theorem hsB_o18 : Nat.sqrt 340 = 18 := by decide +kernel
private theorem hML_o18 : buildCMid 35 35 16 145 (nmin (110 + 1) 35) 0 = cML_o18 := by decide +kernel
private theorem hRL_o18 : buildRInf 1 340 200 1 = rIL_o18 := by decide +kernel
private theorem hTS_o18 : triStatsFast 110 35 35 16 = (31790, 2016880, 714884) := by decide +kernel
private theorem hTR_o18_0 : triRankChunk 81 35 35 16 80 31 0 = 480790 := by decide +kernel
private theorem hTR_o18_1 : triRankChunk 81 35 35 16 31 0 480790 = 754285 := by decide +kernel
private theorem hTR_o18 : triRankFastB 81 110 35 35 16 = 754285 := by
  apply triRankFastB_of_chunk
  rw [show 110 + 1 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o18_0]
  exact hTR_o18_1
private theorem hPK_o18_0 : pluckerChunk 110 35 35 16 145 1 18 cML_o18 rIL_o18 340 40 140 0 0 = (527127, 2741376) := by decide +kernel
private theorem hPK_o18_1 : pluckerChunk 110 35 35 16 145 1 18 cML_o18 rIL_o18 340 40 100 527127 2741376 = (1478439, 23638104) := by decide +kernel
private theorem hPK_o18_2 : pluckerChunk 110 35 35 16 145 1 18 cML_o18 rIL_o18 340 40 60 1478439 23638104 = (1899264, 48077783) := by decide +kernel
private theorem hPK_o18_3 : pluckerChunk 110 35 35 16 145 1 18 cML_o18 rIL_o18 340 40 20 1899264 48077783 = (1931132, 50887971) := by decide +kernel
private theorem hPK_o18_4 : pluckerChunk 110 35 35 16 145 1 18 cML_o18 rIL_o18 340 20 0 1931132 50887971 = (1931132, 50887971) := by decide +kernel
private theorem hPK_o18 : pluckerUGFast 110 35 35 16 145 1 = (1931132, 50887971) := by
  apply pluckerUGFast_of_chunk hMF_o18 hsB_o18 hML_o18 hRL_o18
  rw [show 35 + 145 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o18_0]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o18_1]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o18_2]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o18_3]
  exact hPK_o18_4

-- Row win2.o19: S=81, D=110, w=35, t=35, u=16, g=21, A=86
private def cML_o19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 220, 235, 249, 262, 274, 285, 295, 304, 312, 319, 325, 330, 334, 337, 339]
private def rIL_o19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331]
private theorem hMF_o19 : cFastB 35 35 16 145 35 35 = 340 := by decide +kernel
private theorem hsB_o19 : Nat.sqrt 340 = 18 := by decide +kernel
private theorem hML_o19 : buildCMid 35 35 16 145 (nmin (110 + 1) 35) 0 = cML_o19 := by decide +kernel
private theorem hRL_o19 : buildRInf 21 340 200 1 = rIL_o19 := by decide +kernel
private theorem hTS_o19 : triStatsFast 110 35 35 16 = (31790, 2016880, 714884) := by decide +kernel
private theorem hTR_o19_0 : triRankChunk 81 35 35 16 80 31 0 = 480790 := by decide +kernel
private theorem hTR_o19_1 : triRankChunk 81 35 35 16 31 0 480790 = 754285 := by decide +kernel
private theorem hTR_o19 : triRankFastB 81 110 35 35 16 = 754285 := by
  apply triRankFastB_of_chunk
  rw [show 110 + 1 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o19_0]
  exact hTR_o19_1
private theorem hPK_o19_0 : pluckerChunk 110 35 35 16 145 21 18 cML_o19 rIL_o19 340 40 140 0 0 = (410141, 10474879) := by decide +kernel
private theorem hPK_o19_1 : pluckerChunk 110 35 35 16 145 21 18 cML_o19 rIL_o19 340 40 100 410141 10474879 = (997501, 38429679) := by decide +kernel
private theorem hPK_o19_2 : pluckerChunk 110 35 35 16 145 21 18 cML_o19 rIL_o19 340 40 60 997501 38429679 = (1093176, 46080499) := by decide +kernel
private theorem hPK_o19_3 : pluckerChunk 110 35 35 16 145 21 18 cML_o19 rIL_o19 340 40 20 1093176 46080499 = (1093176, 46080499) := by decide +kernel
private theorem hPK_o19_4 : pluckerChunk 110 35 35 16 145 21 18 cML_o19 rIL_o19 340 20 0 1093176 46080499 = (1093176, 46080499) := by decide +kernel
private theorem hPK_o19 : pluckerUGFast 110 35 35 16 145 21 = (1093176, 46080499) := by
  apply pluckerUGFast_of_chunk hMF_o19 hsB_o19 hML_o19 hRL_o19
  rw [show 35 + 145 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o19_0]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o19_1]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o19_2]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o19_3]
  exact hPK_o19_4

private theorem oneBudget9 (h : ℕ) (hl : 1276 ≤ h) (hu : h ≤ 1400) :
    asymSurplus ⟨81, 110, 35, 35, 16, 21, 86⟩ 1 h := by
  have ht := (triStatsFast_eq 110 35 35 16).symm.trans hTS_o18
  have hr := (triRankFastB_eq 81 110 35 35 16).symm.trans hTR_o18
  have hp := (pluckerUGFast_eq 110 35 35 16 145 1 (by decide) (by decide +kernel)).symm.trans hPK_o18
  have hq := (pluckerUGFast_eq 110 35 35 16 145 21 (by decide) (by decide +kernel)).symm.trans hPK_o19
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (110 : ℕ) + 35 = 145 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win3.o20: S=80, D=109, w=34, t=34, u=15, g=1, A=75
private def cML_o20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_o20 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303]
private theorem hMF_o20 : cFastB 34 34 15 143 34 34 = 320 := by decide +kernel
private theorem hsB_o20 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem hML_o20 : buildCMid 34 34 15 143 (nmin (109 + 1) 34) 0 = cML_o20 := by decide +kernel
private theorem hRL_o20 : buildRInf 1 320 200 1 = rIL_o20 := by decide +kernel
private theorem hTS_o20 : triStatsFast 109 34 34 15 = (29760, 1866160, 648440) := by decide +kernel
private theorem hTR_o20_0 : triRankChunk 80 34 34 15 80 30 0 = 450034 := by decide +kernel
private theorem hTR_o20_1 : triRankChunk 80 34 34 15 30 0 450034 = 696859 := by decide +kernel
private theorem hTR_o20 : triRankFastB 80 109 34 34 15 = 696859 := by
  apply triRankFastB_of_chunk
  rw [show 109 + 1 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o20_0]
  exact hTR_o20_1
private theorem hPK_o20_0 : pluckerChunk 109 34 34 15 143 1 17 cML_o20 rIL_o20 320 40 137 0 0 = (512371, 2709434) := by decide +kernel
private theorem hPK_o20_1 : pluckerChunk 109 34 34 15 143 1 17 cML_o20 rIL_o20 320 40 97 512371 2709434 = (1388176, 22757895) := by decide +kernel
private theorem hPK_o20_2 : pluckerChunk 109 34 34 15 143 1 17 cML_o20 rIL_o20 320 40 57 1388176 22757895 = (1762417, 44866599) := by decide +kernel
private theorem hPK_o20_3 : pluckerChunk 109 34 34 15 143 1 17 cML_o20 rIL_o20 320 40 17 1762417 44866599 = (1785912, 46956270) := by decide +kernel
private theorem hPK_o20_4 : pluckerChunk 109 34 34 15 143 1 17 cML_o20 rIL_o20 320 17 0 1785912 46956270 = (1785912, 46956270) := by decide +kernel
private theorem hPK_o20 : pluckerUGFast 109 34 34 15 143 1 = (1785912, 46956270) := by
  apply pluckerUGFast_of_chunk hMF_o20 hsB_o20 hML_o20 hRL_o20
  rw [show 34 + 143 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o20_0]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o20_1]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o20_2]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o20_3]
  exact hPK_o20_4

-- Row win3.o21: S=80, D=109, w=34, t=34, u=15, g=18, A=75
private def cML_o21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 215, 229, 242, 254, 265, 275, 284, 292, 299, 305, 310, 314, 317, 319]
private def rIL_o21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299]
private theorem hMF_o21 : cFastB 34 34 15 143 34 34 = 320 := by decide +kernel
private theorem hsB_o21 : Nat.sqrt 320 = 17 := by decide +kernel
private theorem hML_o21 : buildCMid 34 34 15 143 (nmin (109 + 1) 34) 0 = cML_o21 := by decide +kernel
private theorem hRL_o21 : buildRInf 18 320 200 1 = rIL_o21 := by decide +kernel
private theorem hTS_o21 : triStatsFast 109 34 34 15 = (29760, 1866160, 648440) := by decide +kernel
private theorem hTR_o21_0 : triRankChunk 80 34 34 15 80 30 0 = 450034 := by decide +kernel
private theorem hTR_o21_1 : triRankChunk 80 34 34 15 30 0 450034 = 696859 := by decide +kernel
private theorem hTR_o21 : triRankFastB 80 109 34 34 15 = 696859 := by
  apply triRankFastB_of_chunk
  rw [show 109 + 1 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o21_0]
  exact hTR_o21_1
private theorem hPK_o21_0 : pluckerChunk 109 34 34 15 143 18 17 cML_o21 rIL_o21 320 40 137 0 0 = (413664, 9410980) := by decide +kernel
private theorem hPK_o21_1 : pluckerChunk 109 34 34 15 143 18 17 cML_o21 rIL_o21 320 40 97 413664 9410980 = (986704, 35538260) := by decide +kernel
private theorem hPK_o21_2 : pluckerChunk 109 34 34 15 143 18 17 cML_o21 rIL_o21 320 40 57 986704 35538260 = (1088650, 43512893) := by decide +kernel
private theorem hPK_o21_3 : pluckerChunk 109 34 34 15 143 18 17 cML_o21 rIL_o21 320 40 17 1088650 43512893 = (1088650, 43512893) := by decide +kernel
private theorem hPK_o21_4 : pluckerChunk 109 34 34 15 143 18 17 cML_o21 rIL_o21 320 17 0 1088650 43512893 = (1088650, 43512893) := by decide +kernel
private theorem hPK_o21 : pluckerUGFast 109 34 34 15 143 18 = (1088650, 43512893) := by
  apply pluckerUGFast_of_chunk hMF_o21 hsB_o21 hML_o21 hRL_o21
  rw [show 34 + 143 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o21_0]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o21_1]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o21_2]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o21_3]
  exact hPK_o21_4

private theorem oneBudget10 (h : ℕ) (hl : 1401 ≤ h) (hu : h ≤ 1480) :
    asymSurplus ⟨80, 109, 34, 34, 15, 18, 75⟩ 1 h := by
  have ht := (triStatsFast_eq 109 34 34 15).symm.trans hTS_o20
  have hr := (triRankFastB_eq 80 109 34 34 15).symm.trans hTR_o20
  have hp := (pluckerUGFast_eq 109 34 34 15 143 1 (by decide) (by decide +kernel)).symm.trans hPK_o20
  have hq := (pluckerUGFast_eq 109 34 34 15 143 18 (by decide) (by decide +kernel)).symm.trans hPK_o21
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (109 : ℕ) + 34 = 143 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win4.o22: S=78, D=106, w=34, t=34, u=16, g=1, A=71
private def cML_o22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 203, 218, 232, 245, 257, 268, 278, 287, 295, 302, 308, 313, 317, 320, 322]
private def rIL_o22 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321]
private theorem hMF_o22 : cFastB 34 34 16 140 34 34 = 323 := by decide +kernel
private theorem hsB_o22 : Nat.sqrt 323 = 17 := by decide +kernel
private theorem hML_o22 : buildCMid 34 34 16 140 (nmin (106 + 1) 34) 0 = cML_o22 := by decide +kernel
private theorem hRL_o22 : buildRInf 1 323 200 1 = rIL_o22 := by decide +kernel
private theorem hTS_o22 : triStatsFast 106 34 34 16 = (29070, 1779084, 635868) := by decide +kernel
private theorem hTR_o22_0 : triRankChunk 78 34 34 16 80 27 0 = 467553 := by decide +kernel
private theorem hTR_o22_1 : triRankChunk 78 34 34 16 27 0 467553 = 662927 := by decide +kernel
private theorem hTR_o22 : triRankFastB 78 106 34 34 16 = 662927 := by
  apply triRankFastB_of_chunk
  rw [show 106 + 1 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_o22_0]
  exact hTR_o22_1
private theorem hPK_o22_0 : pluckerChunk 106 34 34 16 140 1 17 cML_o22 rIL_o22 323 40 134 0 0 = (497343, 2621099) := by decide +kernel
private theorem hPK_o22_1 : pluckerChunk 106 34 34 16 140 1 17 cML_o22 rIL_o22 323 40 94 497343 2621099 = (1343986, 21841685) := by decide +kernel
private theorem hPK_o22_2 : pluckerChunk 106 34 34 16 140 1 17 cML_o22 rIL_o22 323 40 54 1343986 21841685 = (1685405, 41811709) := by decide +kernel
private theorem hPK_o22_3 : pluckerChunk 106 34 34 16 140 1 17 cML_o22 rIL_o22 323 40 14 1685405 41811709 = (1701029, 43188374) := by decide +kernel
private theorem hPK_o22_4 : pluckerChunk 106 34 34 16 140 1 17 cML_o22 rIL_o22 323 14 0 1701029 43188374 = (1701029, 43188374) := by decide +kernel
private theorem hPK_o22 : pluckerUGFast 106 34 34 16 140 1 = (1701029, 43188374) := by
  apply pluckerUGFast_of_chunk hMF_o22 hsB_o22 hML_o22 hRL_o22
  rw [show 34 + 140 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o22_0]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o22_1]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o22_2]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o22_3]
  exact hPK_o22_4

-- Row win4.o23: S=78, D=106, w=34, t=34, u=16, g=17, A=71
private def cML_o23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 203, 218, 232, 245, 257, 268, 278, 287, 295, 302, 308, 313, 317, 320, 322]
private def rIL_o23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297]
private theorem hMF_o23 : cFastB 34 34 16 140 34 34 = 323 := by decide +kernel
private theorem hsB_o23 : Nat.sqrt 323 = 17 := by decide +kernel
private theorem hML_o23 : buildCMid 34 34 16 140 (nmin (106 + 1) 34) 0 = cML_o23 := by decide +kernel
private theorem hRL_o23 : buildRInf 17 323 200 1 = rIL_o23 := by decide +kernel
private theorem hTS_o23 : triStatsFast 106 34 34 16 = (29070, 1779084, 635868) := by decide +kernel
private theorem hTR_o23_0 : triRankChunk 78 34 34 16 80 27 0 = 467553 := by decide +kernel
private theorem hTR_o23_1 : triRankChunk 78 34 34 16 27 0 467553 = 662927 := by decide +kernel
private theorem hTR_o23 : triRankFastB 78 106 34 34 16 = 662927 := by
  apply triRankFastB_of_chunk
  rw [show 106 + 1 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_o23_0]
  exact hTR_o23_1
private theorem hPK_o23_0 : pluckerChunk 106 34 34 16 140 17 17 cML_o23 rIL_o23 323 40 134 0 0 = (403961, 8776368) := by decide +kernel
private theorem hPK_o23_1 : pluckerChunk 106 34 34 16 140 17 17 cML_o23 rIL_o23 323 40 94 403961 8776368 = (957461, 33348428) := by decide +kernel
private theorem hPK_o23_2 : pluckerChunk 106 34 34 16 140 17 17 cML_o23 rIL_o23 323 40 54 957461 33348428 = (1045586, 40100072) := by decide +kernel
private theorem hPK_o23_3 : pluckerChunk 106 34 34 16 140 17 17 cML_o23 rIL_o23 323 40 14 1045586 40100072 = (1045586, 40100072) := by decide +kernel
private theorem hPK_o23_4 : pluckerChunk 106 34 34 16 140 17 17 cML_o23 rIL_o23 323 14 0 1045586 40100072 = (1045586, 40100072) := by decide +kernel
private theorem hPK_o23 : pluckerUGFast 106 34 34 16 140 17 = (1045586, 40100072) := by
  apply pluckerUGFast_of_chunk hMF_o23 hsB_o23 hML_o23 hRL_o23
  rw [show 34 + 140 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o23_0]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o23_1]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o23_2]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o23_3]
  exact hPK_o23_4

private theorem oneBudget11 (h : ℕ) (hl : 1481 ≤ h) (hu : h ≤ 1560) :
    asymSurplus ⟨78, 106, 34, 34, 16, 17, 71⟩ 1 h := by
  have ht := (triStatsFast_eq 106 34 34 16).symm.trans hTS_o22
  have hr := (triRankFastB_eq 78 106 34 34 16).symm.trans hTR_o22
  have hp := (pluckerUGFast_eq 106 34 34 16 140 1 (by decide) (by decide +kernel)).symm.trans hPK_o22
  have hq := (pluckerUGFast_eq 106 34 34 16 140 17 (by decide) (by decide +kernel)).symm.trans hPK_o23
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (106 : ℕ) + 34 = 140 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win5.o24: S=77, D=105, w=33, t=33, u=15, g=1, A=74
private def cML_o24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 199, 213, 226, 238, 249, 259, 268, 276, 283, 289, 294, 298, 301, 303]
private def rIL_o24 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303]
private theorem hMF_o24 : cFastB 33 33 15 138 33 33 = 304 := by decide +kernel
private theorem hsB_o24 : Nat.sqrt 304 = 17 := by decide +kernel
private theorem hML_o24 : buildCMid 33 33 15 138 (nmin (105 + 1) 33) 0 = cML_o24 := by decide +kernel
private theorem hRL_o24 : buildRInf 1 304 200 1 = rIL_o24 := by decide +kernel
private theorem hTS_o24 : triStatsFast 105 33 33 15 = (27208, 1645096, 576552) := by decide +kernel
private theorem hTR_o24_0 : triRankChunk 77 33 33 15 80 26 0 = 437565 := by decide +kernel
private theorem hTR_o24_1 : triRankChunk 77 33 33 15 26 0 437565 = 611963 := by decide +kernel
private theorem hTR_o24 : triRankFastB 77 105 33 33 15 = 611963 := by
  apply triRankFastB_of_chunk
  rw [show 105 + 1 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o24_0]
  exact hTR_o24_1
private theorem hPK_o24_0 : pluckerChunk 105 33 33 15 138 1 17 cML_o24 rIL_o24 304 40 131 0 0 = (482179, 2588725) := by decide +kernel
private theorem hPK_o24_1 : pluckerChunk 105 33 33 15 138 1 17 cML_o24 rIL_o24 304 40 91 482179 2588725 = (1260328, 20977760) := by decide +kernel
private theorem hPK_o24_2 : pluckerChunk 105 33 33 15 138 1 17 cML_o24 rIL_o24 304 40 51 1260328 20977760 = (1561484, 38869961) := by decide +kernel
private theorem hPK_o24_3 : pluckerChunk 105 33 33 15 138 1 17 cML_o24 rIL_o24 304 40 11 1561484 38869961 = (1572144, 39817768) := by decide +kernel
private theorem hPK_o24_4 : pluckerChunk 105 33 33 15 138 1 17 cML_o24 rIL_o24 304 11 0 1572144 39817768 = (1572144, 39817768) := by decide +kernel
private theorem hPK_o24 : pluckerUGFast 105 33 33 15 138 1 = (1572144, 39817768) := by
  apply pluckerUGFast_of_chunk hMF_o24 hsB_o24 hML_o24 hRL_o24
  rw [show 33 + 138 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o24_0]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o24_1]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o24_2]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o24_3]
  exact hPK_o24_4

-- Row win5.o25: S=77, D=105, w=33, t=33, u=15, g=18, A=74
private def cML_o25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 199, 213, 226, 238, 249, 259, 268, 276, 283, 289, 294, 298, 301, 303]
private def rIL_o25 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299]
private theorem hMF_o25 : cFastB 33 33 15 138 33 33 = 304 := by decide +kernel
private theorem hsB_o25 : Nat.sqrt 304 = 17 := by decide +kernel
private theorem hML_o25 : buildCMid 33 33 15 138 (nmin (105 + 1) 33) 0 = cML_o25 := by decide +kernel
private theorem hRL_o25 : buildRInf 18 304 200 1 = rIL_o25 := by decide +kernel
private theorem hTS_o25 : triStatsFast 105 33 33 15 = (27208, 1645096, 576552) := by decide +kernel
private theorem hTR_o25_0 : triRankChunk 77 33 33 15 80 26 0 = 437565 := by decide +kernel
private theorem hTR_o25_1 : triRankChunk 77 33 33 15 26 0 437565 = 611963 := by decide +kernel
private theorem hTR_o25 : triRankFastB 77 105 33 33 15 = 611963 := by
  apply triRankFastB_of_chunk
  rw [show 105 + 1 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o25_0]
  exact hTR_o25_1
private theorem hPK_o25_0 : pluckerChunk 105 33 33 15 138 18 17 cML_o25 rIL_o25 304 40 131 0 0 = (384304, 8824431) := by decide +kernel
private theorem hPK_o25_1 : pluckerChunk 105 33 33 15 138 18 17 cML_o25 rIL_o25 304 40 91 384304 8824431 = (875744, 31498991) := by decide +kernel
private theorem hPK_o25_2 : pluckerChunk 105 33 33 15 138 18 17 cML_o25 rIL_o25 304 40 51 875744 31498991 = (942498, 36694226) := by decide +kernel
private theorem hPK_o25_3 : pluckerChunk 105 33 33 15 138 18 17 cML_o25 rIL_o25 304 40 11 942498 36694226 = (942498, 36694226) := by decide +kernel
private theorem hPK_o25_4 : pluckerChunk 105 33 33 15 138 18 17 cML_o25 rIL_o25 304 11 0 942498 36694226 = (942498, 36694226) := by decide +kernel
private theorem hPK_o25 : pluckerUGFast 105 33 33 15 138 18 = (942498, 36694226) := by
  apply pluckerUGFast_of_chunk hMF_o25 hsB_o25 hML_o25 hRL_o25
  rw [show 33 + 138 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o25_0]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o25_1]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o25_2]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o25_3]
  exact hPK_o25_4

private theorem oneBudget12 (h : ℕ) (hl : 1561 ≤ h) (hu : h ≤ 1660) :
    asymSurplus ⟨77, 105, 33, 33, 15, 18, 74⟩ 1 h := by
  have ht := (triStatsFast_eq 105 33 33 15).symm.trans hTS_o24
  have hr := (triRankFastB_eq 77 105 33 33 15).symm.trans hTR_o24
  have hp := (pluckerUGFast_eq 105 33 33 15 138 1 (by decide) (by decide +kernel)).symm.trans hPK_o24
  have hq := (pluckerUGFast_eq 105 33 33 15 138 18 (by decide) (by decide +kernel)).symm.trans hPK_o25
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (105 : ℕ) + 33 = 138 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win6.o26: S=88, D=120, w=37, t=37, u=17, g=4, A=83
private def cML_o26 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 242, 258, 273, 287, 300, 312, 323, 333, 342, 350, 357, 363, 368, 372, 375, 377]
private def rIL_o26 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370]
private theorem hMF_o26 : cFastB 37 37 17 157 37 37 = 378 := by decide +kernel
private theorem hsB_o26 : Nat.sqrt 378 = 19 := by decide +kernel
private theorem hML_o26 : buildCMid 37 37 17 157 (nmin (120 + 1) 37) 0 = cML_o26 := by decide +kernel
private theorem hRL_o26 : buildRInf 4 378 200 1 = rIL_o26 := by decide +kernel
private theorem hTS_o26 : triStatsFast 120 37 37 17 = (38745, 2671074, 922758) := by decide +kernel
private theorem hTR_o26_0 : triRankChunk 88 37 37 17 80 41 0 = 486060 := by decide +kernel
private theorem hTR_o26_1 : triRankChunk 88 37 37 17 41 0 486060 = 997746 := by decide +kernel
private theorem hTR_o26 : triRankFastB 88 120 37 37 17 = 997746 := by
  apply triRankFastB_of_chunk
  rw [show 120 + 1 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o26_0]
  exact hTR_o26_1
private theorem hPK_o26_0 : pluckerChunk 120 37 37 17 157 4 19 cML_o26 rIL_o26 378 40 154 0 0 = (579603, 4707315) := by decide +kernel
private theorem hPK_o26_1 : pluckerChunk 120 37 37 17 157 4 19 cML_o26 rIL_o26 378 40 114 579603 4707315 = (1712601, 34201138) := by decide +kernel
private theorem hPK_o26_2 : pluckerChunk 120 37 37 17 157 4 19 cML_o26 rIL_o26 378 40 74 1712601 34201138 = (2249217, 68134424) := by decide +kernel
private theorem hPK_o26_3 : pluckerChunk 120 37 37 17 157 4 19 cML_o26 rIL_o26 378 40 34 2249217 68134424 = (2306750, 73558837) := by decide +kernel
private theorem hPK_o26_4 : pluckerChunk 120 37 37 17 157 4 19 cML_o26 rIL_o26 378 34 0 2306750 73558837 = (2306750, 73558837) := by decide +kernel
private theorem hPK_o26 : pluckerUGFast 120 37 37 17 157 4 = (2306750, 73558837) := by
  apply pluckerUGFast_of_chunk hMF_o26 hsB_o26 hML_o26 hRL_o26
  rw [show 37 + 157 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o26_0]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o26_1]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o26_2]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o26_3]
  exact hPK_o26_4

-- Row win6.o27: S=88, D=120, w=37, t=37, u=17, g=20, A=83
private def cML_o27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 242, 258, 273, 287, 300, 312, 323, 333, 342, 350, 357, 363, 368, 372, 375, 377]
private def rIL_o27 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362]
private theorem hMF_o27 : cFastB 37 37 17 157 37 37 = 378 := by decide +kernel
private theorem hsB_o27 : Nat.sqrt 378 = 19 := by decide +kernel
private theorem hML_o27 : buildCMid 37 37 17 157 (nmin (120 + 1) 37) 0 = cML_o27 := by decide +kernel
private theorem hRL_o27 : buildRInf 20 378 200 1 = rIL_o27 := by decide +kernel
private theorem hTS_o27 : triStatsFast 120 37 37 17 = (38745, 2671074, 922758) := by decide +kernel
private theorem hTR_o27_0 : triRankChunk 88 37 37 17 80 41 0 = 486060 := by decide +kernel
private theorem hTR_o27_1 : triRankChunk 88 37 37 17 41 0 486060 = 997746 := by decide +kernel
private theorem hTR_o27 : triRankFastB 88 120 37 37 17 = 997746 := by
  apply triRankFastB_of_chunk
  rw [show 120 + 1 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o27_0]
  exact hTR_o27_1
private theorem hPK_o27_0 : pluckerChunk 120 37 37 17 157 20 19 cML_o27 rIL_o27 378 40 154 0 0 = (484932, 11744558) := by decide +kernel
private theorem hPK_o27_1 : pluckerChunk 120 37 37 17 157 20 19 cML_o27 rIL_o27 378 40 114 484932 11744558 = (1316016, 49501488) := by decide +kernel
private theorem hPK_o27_2 : pluckerChunk 120 37 37 17 157 20 19 cML_o27 rIL_o27 378 40 74 1316016 49501488 = (1552296, 68557077) := by decide +kernel
private theorem hPK_o27_3 : pluckerChunk 120 37 37 17 157 20 19 cML_o27 rIL_o27 378 40 34 1552296 68557077 = (1552375, 68566256) := by decide +kernel
private theorem hPK_o27_4 : pluckerChunk 120 37 37 17 157 20 19 cML_o27 rIL_o27 378 34 0 1552375 68566256 = (1552375, 68566256) := by decide +kernel
private theorem hPK_o27 : pluckerUGFast 120 37 37 17 157 20 = (1552375, 68566256) := by
  apply pluckerUGFast_of_chunk hMF_o27 hsB_o27 hML_o27 hRL_o27
  rw [show 37 + 157 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o27_0]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o27_1]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o27_2]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o27_3]
  exact hPK_o27_4

private theorem oneBudget13 (h : ℕ) (hl : 1661 ≤ h) (hu : h ≤ 1780) :
    asymSurplus ⟨88, 120, 37, 37, 17, 20, 83⟩ 4 h := by
  have ht := (triStatsFast_eq 120 37 37 17).symm.trans hTS_o26
  have hr := (triRankFastB_eq 88 120 37 37 17).symm.trans hTR_o26
  have hp := (pluckerUGFast_eq 120 37 37 17 157 4 (by decide) (by decide +kernel)).symm.trans hPK_o26
  have hq := (pluckerUGFast_eq 120 37 37 17 157 20 (by decide) (by decide +kernel)).symm.trans hPK_o27
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (120 : ℕ) + 37 = 157 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win7.o28: S=88, D=120, w=37, t=37, u=17, g=4, A=75
private def cML_o28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 242, 258, 273, 287, 300, 312, 323, 333, 342, 350, 357, 363, 368, 372, 375, 377]
private def rIL_o28 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370]
private theorem hMF_o28 : cFastB 37 37 17 157 37 37 = 378 := by decide +kernel
private theorem hsB_o28 : Nat.sqrt 378 = 19 := by decide +kernel
private theorem hML_o28 : buildCMid 37 37 17 157 (nmin (120 + 1) 37) 0 = cML_o28 := by decide +kernel
private theorem hRL_o28 : buildRInf 4 378 200 1 = rIL_o28 := by decide +kernel
private theorem hTS_o28 : triStatsFast 120 37 37 17 = (38745, 2671074, 922758) := by decide +kernel
private theorem hTR_o28_0 : triRankChunk 88 37 37 17 80 41 0 = 486060 := by decide +kernel
private theorem hTR_o28_1 : triRankChunk 88 37 37 17 41 0 486060 = 997746 := by decide +kernel
private theorem hTR_o28 : triRankFastB 88 120 37 37 17 = 997746 := by
  apply triRankFastB_of_chunk
  rw [show 120 + 1 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o28_0]
  exact hTR_o28_1
private theorem hPK_o28_0 : pluckerChunk 120 37 37 17 157 4 19 cML_o28 rIL_o28 378 40 154 0 0 = (579603, 4707315) := by decide +kernel
private theorem hPK_o28_1 : pluckerChunk 120 37 37 17 157 4 19 cML_o28 rIL_o28 378 40 114 579603 4707315 = (1712601, 34201138) := by decide +kernel
private theorem hPK_o28_2 : pluckerChunk 120 37 37 17 157 4 19 cML_o28 rIL_o28 378 40 74 1712601 34201138 = (2249217, 68134424) := by decide +kernel
private theorem hPK_o28_3 : pluckerChunk 120 37 37 17 157 4 19 cML_o28 rIL_o28 378 40 34 2249217 68134424 = (2306750, 73558837) := by decide +kernel
private theorem hPK_o28_4 : pluckerChunk 120 37 37 17 157 4 19 cML_o28 rIL_o28 378 34 0 2306750 73558837 = (2306750, 73558837) := by decide +kernel
private theorem hPK_o28 : pluckerUGFast 120 37 37 17 157 4 = (2306750, 73558837) := by
  apply pluckerUGFast_of_chunk hMF_o28 hsB_o28 hML_o28 hRL_o28
  rw [show 37 + 157 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o28_0]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o28_1]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o28_2]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o28_3]
  exact hPK_o28_4

-- Row win7.o29: S=88, D=120, w=37, t=37, u=17, g=18, A=75
private def cML_o29 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 242, 258, 273, 287, 300, 312, 323, 333, 342, 350, 357, 363, 368, 372, 375, 377]
private def rIL_o29 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357]
private theorem hMF_o29 : cFastB 37 37 17 157 37 37 = 378 := by decide +kernel
private theorem hsB_o29 : Nat.sqrt 378 = 19 := by decide +kernel
private theorem hML_o29 : buildCMid 37 37 17 157 (nmin (120 + 1) 37) 0 = cML_o29 := by decide +kernel
private theorem hRL_o29 : buildRInf 18 378 200 1 = rIL_o29 := by decide +kernel
private theorem hTS_o29 : triStatsFast 120 37 37 17 = (38745, 2671074, 922758) := by decide +kernel
private theorem hTR_o29_0 : triRankChunk 88 37 37 17 80 41 0 = 486060 := by decide +kernel
private theorem hTR_o29_1 : triRankChunk 88 37 37 17 41 0 486060 = 997746 := by decide +kernel
private theorem hTR_o29 : triRankFastB 88 120 37 37 17 = 997746 := by
  apply triRankFastB_of_chunk
  rw [show 120 + 1 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o29_0]
  exact hTR_o29_1
private theorem hPK_o29_0 : pluckerChunk 120 37 37 17 157 18 19 cML_o29 rIL_o29 378 40 154 0 0 = (496717, 11034233) := by decide +kernel
private theorem hPK_o29_1 : pluckerChunk 120 37 37 17 157 18 19 cML_o29 rIL_o29 378 40 114 496717 11034233 = (1358403, 48499550) := by decide +kernel
private theorem hPK_o29_2 : pluckerChunk 120 37 37 17 157 18 19 cML_o29 rIL_o29 378 40 74 1358403 48499550 = (1621844, 69356198) := by decide +kernel
private theorem hPK_o29_3 : pluckerChunk 120 37 37 17 157 18 19 cML_o29 rIL_o29 378 40 34 1621844 69356198 = (1622343, 69412649) := by decide +kernel
private theorem hPK_o29_4 : pluckerChunk 120 37 37 17 157 18 19 cML_o29 rIL_o29 378 34 0 1622343 69412649 = (1622343, 69412649) := by decide +kernel
private theorem hPK_o29 : pluckerUGFast 120 37 37 17 157 18 = (1622343, 69412649) := by
  apply pluckerUGFast_of_chunk hMF_o29 hsB_o29 hML_o29 hRL_o29
  rw [show 37 + 157 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o29_0]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o29_1]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o29_2]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o29_3]
  exact hPK_o29_4

private theorem oneBudget14 (h : ℕ) (hl : 1781 ≤ h) (hu : h ≤ 1940) :
    asymSurplus ⟨88, 120, 37, 37, 17, 18, 75⟩ 4 h := by
  have ht := (triStatsFast_eq 120 37 37 17).symm.trans hTS_o28
  have hr := (triRankFastB_eq 88 120 37 37 17).symm.trans hTR_o28
  have hp := (pluckerUGFast_eq 120 37 37 17 157 4 (by decide) (by decide +kernel)).symm.trans hPK_o28
  have hq := (pluckerUGFast_eq 120 37 37 17 157 18 (by decide) (by decide +kernel)).symm.trans hPK_o29
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (120 : ℕ) + 37 = 157 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win8.o30: S=78, D=106, w=33, t=33, u=15, g=4, A=79
private def cML_o30 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 199, 213, 226, 238, 249, 259, 268, 276, 283, 289, 294, 298, 301, 303]
private def rIL_o30 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294]
private theorem hMF_o30 : cFastB 33 33 15 139 33 33 = 304 := by decide +kernel
private theorem hsB_o30 : Nat.sqrt 304 = 17 := by decide +kernel
private theorem hML_o30 : buildCMid 33 33 15 139 (nmin (106 + 1) 33) 0 = cML_o30 := by decide +kernel
private theorem hRL_o30 : buildRInf 4 304 200 1 = rIL_o30 := by decide +kernel
private theorem hTS_o30 : triStatsFast 106 33 33 15 = (27512, 1677320, 583168) := by decide +kernel
private theorem hTR_o30_0 : triRankChunk 78 33 33 15 80 27 0 = 438937 := by decide +kernel
private theorem hTR_o30_1 : triRankChunk 78 33 33 15 27 0 438937 = 630659 := by decide +kernel
private theorem hTR_o30 : triRankFastB 78 106 33 33 15 = 630659 := by
  apply triRankFastB_of_chunk
  rw [show 106 + 1 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_o30_0]
  exact hTR_o30_1
private theorem hPK_o30_0 : pluckerChunk 106 33 33 15 139 4 17 cML_o30 rIL_o30 304 40 132 0 0 = (469885, 4024833) := by decide +kernel
private theorem hPK_o30_1 : pluckerChunk 106 33 33 15 139 4 17 cML_o30 rIL_o30 304 40 92 469885 4024833 = (1185963, 25125205) := by decide +kernel
private theorem hPK_o30_2 : pluckerChunk 106 33 33 15 139 4 17 cML_o30 rIL_o30 304 40 52 1185963 25125205 = (1422799, 40521297) := by decide +kernel
private theorem hPK_o30_3 : pluckerChunk 106 33 33 15 139 4 17 cML_o30 rIL_o30 304 40 12 1422799 40521297 = (1425279, 40757688) := by decide +kernel
private theorem hPK_o30_4 : pluckerChunk 106 33 33 15 139 4 17 cML_o30 rIL_o30 304 12 0 1425279 40757688 = (1425279, 40757688) := by decide +kernel
private theorem hPK_o30 : pluckerUGFast 106 33 33 15 139 4 = (1425279, 40757688) := by
  apply pluckerUGFast_of_chunk hMF_o30 hsB_o30 hML_o30 hRL_o30
  rw [show 33 + 139 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o30_0]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o30_1]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o30_2]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o30_3]
  exact hPK_o30_4

-- Row win8.o31: S=78, D=106, w=33, t=33, u=15, g=15, A=79
private def cML_o31 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 199, 213, 226, 238, 249, 259, 268, 276, 283, 289, 294, 298, 301, 303]
private def rIL_o31 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290]
private theorem hMF_o31 : cFastB 33 33 15 139 33 33 = 304 := by decide +kernel
private theorem hsB_o31 : Nat.sqrt 304 = 17 := by decide +kernel
private theorem hML_o31 : buildCMid 33 33 15 139 (nmin (106 + 1) 33) 0 = cML_o31 := by decide +kernel
private theorem hRL_o31 : buildRInf 15 304 200 1 = rIL_o31 := by decide +kernel
private theorem hTS_o31 : triStatsFast 106 33 33 15 = (27512, 1677320, 583168) := by decide +kernel
private theorem hTR_o31_0 : triRankChunk 78 33 33 15 80 27 0 = 438937 := by decide +kernel
private theorem hTR_o31_1 : triRankChunk 78 33 33 15 27 0 438937 = 630659 := by decide +kernel
private theorem hTR_o31 : triRankFastB 78 106 33 33 15 = 630659 := by
  apply triRankFastB_of_chunk
  rw [show 106 + 1 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_o31_0]
  exact hTR_o31_1
private theorem hPK_o31_0 : pluckerChunk 106 33 33 15 139 15 17 cML_o31 rIL_o31 304 40 132 0 0 = (406583, 8109719) := by decide +kernel
private theorem hPK_o31_1 : pluckerChunk 106 33 33 15 139 15 17 cML_o31 rIL_o31 304 40 92 406583 8109719 = (947423, 31548359) := by decide +kernel
private theorem hPK_o31_2 : pluckerChunk 106 33 33 15 139 15 17 cML_o31 rIL_o31 304 40 52 947423 31548359 = (1042007, 38720313) := by decide +kernel
private theorem hPK_o31_3 : pluckerChunk 106 33 33 15 139 15 17 cML_o31 rIL_o31 304 40 12 1042007 38720313 = (1042007, 38720313) := by decide +kernel
private theorem hPK_o31_4 : pluckerChunk 106 33 33 15 139 15 17 cML_o31 rIL_o31 304 12 0 1042007 38720313 = (1042007, 38720313) := by decide +kernel
private theorem hPK_o31 : pluckerUGFast 106 33 33 15 139 15 = (1042007, 38720313) := by
  apply pluckerUGFast_of_chunk hMF_o31 hsB_o31 hML_o31 hRL_o31
  rw [show 33 + 139 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o31_0]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o31_1]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o31_2]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o31_3]
  exact hPK_o31_4

private theorem oneBudget15 (h : ℕ) (hl : 1941 ≤ h) (hu : h ≤ 2110) :
    asymSurplus ⟨78, 106, 33, 33, 15, 15, 79⟩ 4 h := by
  have ht := (triStatsFast_eq 106 33 33 15).symm.trans hTS_o30
  have hr := (triRankFastB_eq 78 106 33 33 15).symm.trans hTR_o30
  have hp := (pluckerUGFast_eq 106 33 33 15 139 4 (by decide) (by decide +kernel)).symm.trans hPK_o30
  have hq := (pluckerUGFast_eq 106 33 33 15 139 15 (by decide) (by decide +kernel)).symm.trans hPK_o31
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (106 : ℕ) + 33 = 139 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win9.o32: S=76, D=104, w=32, t=32, u=15, g=4, A=79
private def cML_o32 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 183, 197, 210, 222, 233, 243, 252, 260, 267, 273, 278, 282, 285, 287]
private def rIL_o32 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276]
private theorem hMF_o32 : cFastB 32 32 15 136 32 32 = 288 := by decide +kernel
private theorem hsB_o32 : Nat.sqrt 288 = 16 := by decide +kernel
private theorem hML_o32 : buildCMid 32 32 15 136 (nmin (104 + 1) 32) 0 = cML_o32 := by decide +kernel
private theorem hRL_o32 : buildRInf 4 288 200 1 = rIL_o32 := by decide +kernel
private theorem hTS_o32 : triStatsFast 104 32 32 15 = (25632, 1530984, 527960) := by decide +kernel
private theorem hTR_o32_0 : triRankChunk 76 32 32 15 80 25 0 = 412264 := by decide +kernel
private theorem hTR_o32_1 : triRankChunk 76 32 32 15 25 0 412264 = 568510 := by decide +kernel
private theorem hTR_o32 : triRankFastB 76 104 32 32 15 = 568510 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o32_0]
  exact hTR_o32_1
private theorem hPK_o32_0 : pluckerChunk 104 32 32 15 136 4 16 cML_o32 rIL_o32 288 40 128 0 0 = (449896, 3923255) := by decide +kernel
private theorem hPK_o32_1 : pluckerChunk 104 32 32 15 136 4 16 cML_o32 rIL_o32 288 40 88 449896 3923255 = (1099415, 23632203) := by decide +kernel
private theorem hPK_o32_2 : pluckerChunk 104 32 32 15 136 4 16 cML_o32 rIL_o32 288 40 48 1099415 23632203 = (1296995, 36554647) := by decide +kernel
private theorem hPK_o32_3 : pluckerChunk 104 32 32 15 136 4 16 cML_o32 rIL_o32 288 40 8 1296995 36554647 = (1297831, 36635090) := by decide +kernel
private theorem hPK_o32_4 : pluckerChunk 104 32 32 15 136 4 16 cML_o32 rIL_o32 288 8 0 1297831 36635090 = (1297831, 36635090) := by decide +kernel
private theorem hPK_o32 : pluckerUGFast 104 32 32 15 136 4 = (1297831, 36635090) := by
  apply pluckerUGFast_of_chunk hMF_o32 hsB_o32 hML_o32 hRL_o32
  rw [show 32 + 136 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o32_0]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o32_1]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o32_2]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o32_3]
  exact hPK_o32_4

-- Row win9.o33: S=76, D=104, w=32, t=32, u=15, g=15, A=79
private def cML_o33 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 183, 197, 210, 222, 233, 243, 252, 260, 267, 273, 278, 282, 285, 287]
private def rIL_o33 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265]
private theorem hMF_o33 : cFastB 32 32 15 136 32 32 = 288 := by decide +kernel
private theorem hsB_o33 : Nat.sqrt 288 = 16 := by decide +kernel
private theorem hML_o33 : buildCMid 32 32 15 136 (nmin (104 + 1) 32) 0 = cML_o33 := by decide +kernel
private theorem hRL_o33 : buildRInf 15 288 200 1 = rIL_o33 := by decide +kernel
private theorem hTS_o33 : triStatsFast 104 32 32 15 = (25632, 1530984, 527960) := by decide +kernel
private theorem hTR_o33_0 : triRankChunk 76 32 32 15 80 25 0 = 412264 := by decide +kernel
private theorem hTR_o33_1 : triRankChunk 76 32 32 15 25 0 412264 = 568510 := by decide +kernel
private theorem hTR_o33 : triRankFastB 76 104 32 32 15 = 568510 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o33_0]
  exact hTR_o33_1
private theorem hPK_o33_0 : pluckerChunk 104 32 32 15 136 15 16 cML_o33 rIL_o33 288 40 128 0 0 = (387326, 7818975) := by decide +kernel
private theorem hPK_o33_1 : pluckerChunk 104 32 32 15 136 15 16 cML_o33 rIL_o33 288 40 88 387326 7818975 = (872246, 29179655) := by decide +kernel
private theorem hPK_o33_2 : pluckerChunk 104 32 32 15 136 15 16 cML_o33 rIL_o33 288 40 48 872246 29179655 = (945654, 34756364) := by decide +kernel
private theorem hPK_o33_3 : pluckerChunk 104 32 32 15 136 15 16 cML_o33 rIL_o33 288 40 8 945654 34756364 = (945654, 34756364) := by decide +kernel
private theorem hPK_o33_4 : pluckerChunk 104 32 32 15 136 15 16 cML_o33 rIL_o33 288 8 0 945654 34756364 = (945654, 34756364) := by decide +kernel
private theorem hPK_o33 : pluckerUGFast 104 32 32 15 136 15 = (945654, 34756364) := by
  apply pluckerUGFast_of_chunk hMF_o33 hsB_o33 hML_o33 hRL_o33
  rw [show 32 + 136 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o33_0]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o33_1]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o33_2]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o33_3]
  exact hPK_o33_4

private theorem oneBudget16 (h : ℕ) (hl : 2111 ≤ h) (hu : h ≤ 2280) :
    asymSurplus ⟨76, 104, 32, 32, 15, 15, 79⟩ 4 h := by
  have ht := (triStatsFast_eq 104 32 32 15).symm.trans hTS_o32
  have hr := (triRankFastB_eq 76 104 32 32 15).symm.trans hTR_o32
  have hp := (pluckerUGFast_eq 104 32 32 15 136 4 (by decide) (by decide +kernel)).symm.trans hPK_o32
  have hq := (pluckerUGFast_eq 104 32 32 15 136 15 (by decide) (by decide +kernel)).symm.trans hPK_o33
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (104 : ℕ) + 32 = 136 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win10.o34: S=75, D=102, w=31, t=31, u=14, g=4, A=79
private def cML_o34 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 179, 192, 204, 215, 225, 234, 242, 249, 255, 260, 264, 267, 269]
private def rIL_o34 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259]
private theorem hMF_o34 : cFastB 31 31 14 133 31 31 = 270 := by decide +kernel
private theorem hsB_o34 : Nat.sqrt 270 = 16 := by decide +kernel
private theorem hML_o34 : buildCMid 31 31 14 133 (nmin (102 + 1) 31) 0 = cML_o34 := by decide +kernel
private theorem hRL_o34 : buildRInf 4 270 200 1 = rIL_o34 := by decide +kernel
private theorem hTS_o34 : triStatsFast 102 31 31 14 = (23625, 1381815, 470255) := by decide +kernel
private theorem hTR_o34_0 : triRankChunk 75 31 31 14 80 23 0 = 396515 := by decide +kernel
private theorem hTR_o34_1 : triRankChunk 75 31 31 14 23 0 396515 = 522605 := by decide +kernel
private theorem hTR_o34 : triRankFastB 75 102 31 31 14 = 522605 := by
  apply triRankFastB_of_chunk
  rw [show 102 + 1 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o34_0]
  exact hTR_o34_1
private theorem hPK_o34_0 : pluckerChunk 102 31 31 14 133 4 16 cML_o34 rIL_o34 270 40 124 0 0 = (427368, 3815995) := by decide +kernel
private theorem hPK_o34_1 : pluckerChunk 102 31 31 14 133 4 16 cML_o34 rIL_o34 270 40 84 427368 3815995 = (1008173, 22004664) := by decide +kernel
private theorem hPK_o34_2 : pluckerChunk 102 31 31 14 133 4 16 cML_o34 rIL_o34 270 40 44 1008173 22004664 = (1168458, 32550353) := by decide +kernel
private theorem hPK_o34_3 : pluckerChunk 102 31 31 14 133 4 16 cML_o34 rIL_o34 270 40 4 1168458 32550353 = (1168591, 32563343) := by decide +kernel
private theorem hPK_o34_4 : pluckerChunk 102 31 31 14 133 4 16 cML_o34 rIL_o34 270 4 0 1168591 32563343 = (1168591, 32563343) := by decide +kernel
private theorem hPK_o34 : pluckerUGFast 102 31 31 14 133 4 = (1168591, 32563343) := by
  apply pluckerUGFast_of_chunk hMF_o34 hsB_o34 hML_o34 hRL_o34
  rw [show 31 + 133 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o34_0]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o34_1]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o34_2]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o34_3]
  exact hPK_o34_4

-- Row win10.o35: S=75, D=102, w=31, t=31, u=14, g=15, A=79
private def cML_o35 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 179, 192, 204, 215, 225, 234, 242, 249, 255, 260, 264, 267, 269]
private def rIL_o35 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265]
private theorem hMF_o35 : cFastB 31 31 14 133 31 31 = 270 := by decide +kernel
private theorem hsB_o35 : Nat.sqrt 270 = 16 := by decide +kernel
private theorem hML_o35 : buildCMid 31 31 14 133 (nmin (102 + 1) 31) 0 = cML_o35 := by decide +kernel
private theorem hRL_o35 : buildRInf 15 270 200 1 = rIL_o35 := by decide +kernel
private theorem hTS_o35 : triStatsFast 102 31 31 14 = (23625, 1381815, 470255) := by decide +kernel
private theorem hTR_o35_0 : triRankChunk 75 31 31 14 80 23 0 = 396515 := by decide +kernel
private theorem hTR_o35_1 : triRankChunk 75 31 31 14 23 0 396515 = 522605 := by decide +kernel
private theorem hTR_o35 : triRankFastB 75 102 31 31 14 = 522605 := by
  apply triRankFastB_of_chunk
  rw [show 102 + 1 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o35_0]
  exact hTR_o35_1
private theorem hPK_o35_0 : pluckerChunk 102 31 31 14 133 15 16 cML_o35 rIL_o35 270 40 124 0 0 = (366047, 7490773) := by decide +kernel
private theorem hPK_o35_1 : pluckerChunk 102 31 31 14 133 15 16 cML_o35 rIL_o35 270 40 84 366047 7490773 = (794447, 26678073) := by decide +kernel
private theorem hPK_o35_2 : pluckerChunk 102 31 31 14 133 15 16 cML_o35 rIL_o35 270 40 44 794447 26678073 = (849387, 30863257) := by decide +kernel
private theorem hPK_o35_3 : pluckerChunk 102 31 31 14 133 15 16 cML_o35 rIL_o35 270 40 4 849387 30863257 = (849387, 30863257) := by decide +kernel
private theorem hPK_o35_4 : pluckerChunk 102 31 31 14 133 15 16 cML_o35 rIL_o35 270 4 0 849387 30863257 = (849387, 30863257) := by decide +kernel
private theorem hPK_o35 : pluckerUGFast 102 31 31 14 133 15 = (849387, 30863257) := by
  apply pluckerUGFast_of_chunk hMF_o35 hsB_o35 hML_o35 hRL_o35
  rw [show 31 + 133 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o35_0]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o35_1]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o35_2]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o35_3]
  exact hPK_o35_4

private theorem oneBudget17 (h : ℕ) (hl : 2281 ≤ h) (hu : h ≤ 2365) :
    asymSurplus ⟨75, 102, 31, 31, 14, 15, 79⟩ 4 h := by
  have ht := (triStatsFast_eq 102 31 31 14).symm.trans hTS_o34
  have hr := (triRankFastB_eq 75 102 31 31 14).symm.trans hTR_o34
  have hp := (pluckerUGFast_eq 102 31 31 14 133 4 (by decide) (by decide +kernel)).symm.trans hPK_o34
  have hq := (pluckerUGFast_eq 102 31 31 14 133 15 (by decide) (by decide +kernel)).symm.trans hPK_o35
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (102 : ℕ) + 31 = 133 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win11.o36: S=73, D=99, w=31, t=31, u=14, g=4, A=84
private def cML_o36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 179, 192, 204, 215, 225, 234, 242, 249, 255, 260, 264, 267, 269]
private def rIL_o36 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259]
private theorem hMF_o36 : cFastB 31 31 14 130 31 31 = 270 := by decide +kernel
private theorem hsB_o36 : Nat.sqrt 270 = 16 := by decide +kernel
private theorem hML_o36 : buildCMid 31 31 14 130 (nmin (99 + 1) 31) 0 = cML_o36 := by decide +kernel
private theorem hRL_o36 : buildRInf 4 270 200 1 = rIL_o36 := by decide +kernel
private theorem hTS_o36 : triStatsFast 99 31 31 14 = (22815, 1300005, 453710) := by decide +kernel
private theorem hTR_o36_0 : triRankChunk 73 31 31 14 80 20 0 = 402401 := by decide +kernel
private theorem hTR_o36_1 : triRankChunk 73 31 31 14 20 0 402401 = 490734 := by decide +kernel
private theorem hTR_o36 : triRankFastB 73 99 31 31 14 = 490734 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o36_0]
  exact hTR_o36_1
private theorem hPK_o36_0 : pluckerChunk 99 31 31 14 130 4 16 cML_o36 rIL_o36 270 40 121 0 0 = (411513, 3673864) := by decide +kernel
private theorem hPK_o36_1 : pluckerChunk 99 31 31 14 130 4 16 cML_o36 rIL_o36 270 40 81 411513 3673864 = (959918, 20769948) := by decide +kernel
private theorem hPK_o36_2 : pluckerChunk 99 31 31 14 130 4 16 cML_o36 rIL_o36 270 40 41 959918 20769948 = (1094137, 29480531) := by decide +kernel
private theorem hPK_o36_3 : pluckerChunk 99 31 31 14 130 4 16 cML_o36 rIL_o36 270 40 1 1094137 29480531 = (1094137, 29480531) := by decide +kernel
private theorem hPK_o36_4 : pluckerChunk 99 31 31 14 130 4 16 cML_o36 rIL_o36 270 1 0 1094137 29480531 = (1094137, 29480531) := by decide +kernel
private theorem hPK_o36 : pluckerUGFast 99 31 31 14 130 4 = (1094137, 29480531) := by
  apply pluckerUGFast_of_chunk hMF_o36 hsB_o36 hML_o36 hRL_o36
  rw [show 31 + 130 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o36_0]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o36_1]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o36_2]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o36_3]
  exact hPK_o36_4

-- Row win11.o37: S=73, D=99, w=31, t=31, u=14, g=16, A=84
private def cML_o37 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 179, 192, 204, 215, 225, 234, 242, 249, 255, 260, 264, 267, 269]
private def rIL_o37 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268]
private theorem hMF_o37 : cFastB 31 31 14 130 31 31 = 270 := by decide +kernel
private theorem hsB_o37 : Nat.sqrt 270 = 16 := by decide +kernel
private theorem hML_o37 : buildCMid 31 31 14 130 (nmin (99 + 1) 31) 0 = cML_o37 := by decide +kernel
private theorem hRL_o37 : buildRInf 16 270 200 1 = rIL_o37 := by decide +kernel
private theorem hTS_o37 : triStatsFast 99 31 31 14 = (22815, 1300005, 453710) := by decide +kernel
private theorem hTR_o37_0 : triRankChunk 73 31 31 14 80 20 0 = 402401 := by decide +kernel
private theorem hTR_o37_1 : triRankChunk 73 31 31 14 20 0 402401 = 490734 := by decide +kernel
private theorem hTR_o37 : triRankFastB 73 99 31 31 14 = 490734 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o37_0]
  exact hTR_o37_1
private theorem hPK_o37_0 : pluckerChunk 99 31 31 14 130 16 16 cML_o37 rIL_o37 270 40 121 0 0 = (344862, 7402684) := by decide +kernel
private theorem hPK_o37_1 : pluckerChunk 99 31 31 14 130 16 16 cML_o37 rIL_o37 270 40 81 344862 7402684 = (729822, 24906944) := by decide +kernel
private theorem hPK_o37_2 : pluckerChunk 99 31 31 14 130 16 16 cML_o37 rIL_o37 270 40 41 729822 24906944 = (765554, 27631014) := by decide +kernel
private theorem hPK_o37_3 : pluckerChunk 99 31 31 14 130 16 16 cML_o37 rIL_o37 270 40 1 765554 27631014 = (765554, 27631014) := by decide +kernel
private theorem hPK_o37_4 : pluckerChunk 99 31 31 14 130 16 16 cML_o37 rIL_o37 270 1 0 765554 27631014 = (765554, 27631014) := by decide +kernel
private theorem hPK_o37 : pluckerUGFast 99 31 31 14 130 16 = (765554, 27631014) := by
  apply pluckerUGFast_of_chunk hMF_o37 hsB_o37 hML_o37 hRL_o37
  rw [show 31 + 130 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o37_0]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o37_1]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o37_2]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o37_3]
  exact hPK_o37_4

private theorem oneBudget18 (h : ℕ) (hl : 2366 ≤ h) (hu : h ≤ 2450) :
    asymSurplus ⟨73, 99, 31, 31, 14, 16, 84⟩ 4 h := by
  have ht := (triStatsFast_eq 99 31 31 14).symm.trans hTS_o36
  have hr := (triRankFastB_eq 73 99 31 31 14).symm.trans hTR_o36
  have hp := (pluckerUGFast_eq 99 31 31 14 130 4 (by decide) (by decide +kernel)).symm.trans hPK_o36
  have hq := (pluckerUGFast_eq 99 31 31 14 130 16 (by decide) (by decide +kernel)).symm.trans hPK_o37
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (99 : ℕ) + 31 = 130 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win12.o38: S=73, D=100, w=30, t=30, u=14, g=4, A=84
private def cML_o38 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 164, 177, 189, 200, 210, 219, 227, 234, 240, 245, 249, 252, 254]
private def rIL_o38 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242]
private theorem hMF_o38 : cFastB 30 30 14 130 30 30 = 255 := by decide +kernel
private theorem hsB_o38 : Nat.sqrt 255 = 15 := by decide +kernel
private theorem hML_o38 : buildCMid 30 30 14 130 (nmin (100 + 1) 30) 0 = cML_o38 := by decide +kernel
private theorem hRL_o38 : buildRInf 4 255 200 1 = rIL_o38 := by decide +kernel
private theorem hTS_o38 : triStatsFast 100 30 30 14 = (21930, 1255535, 423420) := by decide +kernel
private theorem hTR_o38_0 : triRankChunk 73 30 30 14 80 21 0 = 370216 := by decide +kernel
private theorem hTR_o38_1 : triRankChunk 73 30 30 14 21 0 370216 = 468821 := by decide +kernel
private theorem hTR_o38 : triRankFastB 73 100 30 30 14 = 468821 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o38_0]
  exact hTR_o38_1
private theorem hPK_o38_0 : pluckerChunk 100 30 30 14 130 4 15 cML_o38 rIL_o38 255 40 120 0 0 = (406425, 3710850) := by decide +kernel
private theorem hPK_o38_1 : pluckerChunk 100 30 30 14 130 4 15 cML_o38 rIL_o38 255 40 80 406425 3710850 = (929219, 20544891) := by decide +kernel
private theorem hPK_o38_2 : pluckerChunk 100 30 30 14 130 4 15 cML_o38 rIL_o38 255 40 40 929219 20544891 = (1059150, 29124231) := by decide +kernel
private theorem hPK_o38_3 : pluckerChunk 100 30 30 14 130 4 15 cML_o38 rIL_o38 255 40 0 1059150 29124231 = (1059150, 29124231) := by decide +kernel
private theorem hPK_o38 : pluckerUGFast 100 30 30 14 130 4 = (1059150, 29124231) := by
  apply pluckerUGFast_of_chunk hMF_o38 hsB_o38 hML_o38 hRL_o38
  rw [show 30 + 130 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o38_0]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o38_1]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o38_2]
  exact hPK_o38_3

-- Row win12.o39: S=73, D=100, w=30, t=30, u=14, g=16, A=84
private def cML_o39 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 164, 177, 189, 200, 210, 219, 227, 234, 240, 245, 249, 252, 254]
private def rIL_o39 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242]
private theorem hMF_o39 : cFastB 30 30 14 130 30 30 = 255 := by decide +kernel
private theorem hsB_o39 : Nat.sqrt 255 = 15 := by decide +kernel
private theorem hML_o39 : buildCMid 30 30 14 130 (nmin (100 + 1) 30) 0 = cML_o39 := by decide +kernel
private theorem hRL_o39 : buildRInf 16 255 200 1 = rIL_o39 := by decide +kernel
private theorem hTS_o39 : triStatsFast 100 30 30 14 = (21930, 1255535, 423420) := by decide +kernel
private theorem hTR_o39_0 : triRankChunk 73 30 30 14 80 21 0 = 370216 := by decide +kernel
private theorem hTR_o39_1 : triRankChunk 73 30 30 14 21 0 370216 = 468821 := by decide +kernel
private theorem hTR_o39 : triRankFastB 73 100 30 30 14 = 468821 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o39_0]
  exact hTR_o39_1
private theorem hPK_o39_0 : pluckerChunk 100 30 30 14 130 16 15 cML_o39 rIL_o39 255 40 120 0 0 = (341045, 7413962) := by decide +kernel
private theorem hPK_o39_1 : pluckerChunk 100 30 30 14 130 16 15 cML_o39 rIL_o39 255 40 80 341045 7413962 = (711225, 24574862) := by decide +kernel
private theorem hPK_o39_2 : pluckerChunk 100 30 30 14 130 16 15 cML_o39 rIL_o39 255 40 40 711225 24574862 = (747475, 27370056) := by decide +kernel
private theorem hPK_o39_3 : pluckerChunk 100 30 30 14 130 16 15 cML_o39 rIL_o39 255 40 0 747475 27370056 = (747475, 27370056) := by decide +kernel
private theorem hPK_o39 : pluckerUGFast 100 30 30 14 130 16 = (747475, 27370056) := by
  apply pluckerUGFast_of_chunk hMF_o39 hsB_o39 hML_o39 hRL_o39
  rw [show 30 + 130 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o39_0]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o39_1]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o39_2]
  exact hPK_o39_3

private theorem oneBudget19 (h : ℕ) (hl : 2451 ≤ h) (hu : h ≤ 2550) :
    asymSurplus ⟨73, 100, 30, 30, 14, 16, 84⟩ 4 h := by
  have ht := (triStatsFast_eq 100 30 30 14).symm.trans hTS_o38
  have hr := (triRankFastB_eq 73 100 30 30 14).symm.trans hTR_o38
  have hp := (pluckerUGFast_eq 100 30 30 14 130 4 (by decide) (by decide +kernel)).symm.trans hPK_o38
  have hq := (pluckerUGFast_eq 100 30 30 14 130 16 (by decide) (by decide +kernel)).symm.trans hPK_o39
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (100 : ℕ) + 30 = 130 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win13.o40: S=52, D=71, w=20, t=20, u=9, g=0, A=77
private def cML_o40 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_o40 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem hMF_o40 : cFastB 20 20 9 91 20 20 = 120 := by decide +kernel
private theorem hsB_o40 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_o40 : buildCMid 20 20 9 91 (nmin (71 + 1) 20) 0 = cML_o40 := by decide +kernel
private theorem hRL_o40 : buildRInf 0 120 200 1 = rIL_o40 := by decide +kernel
private theorem hTS_o40 : triStatsFast 71 20 20 9 = (7440, 300110, 95230) := by decide +kernel
private theorem hTR_o40_0 : triRankChunk 52 20 20 9 72 0 0 = 115565 := by decide +kernel
private theorem hTR_o40 : triRankFastB 52 71 20 20 9 = 115565 := by
  apply triRankFastB_of_chunk
  exact hTR_o40_0
private theorem hPK_o40_0 : pluckerChunk 71 20 20 9 91 0 10 cML_o40 rIL_o40 120 40 71 0 0 = (179050, 1214463) := by decide +kernel
private theorem hPK_o40_1 : pluckerChunk 71 20 20 9 91 0 10 cML_o40 rIL_o40 120 40 31 179050 1214463 = (297450, 4988407) := by decide +kernel
private theorem hPK_o40_2 : pluckerChunk 71 20 20 9 91 0 10 cML_o40 rIL_o40 120 31 0 297450 4988407 = (300110, 5148497) := by decide +kernel
private theorem hPK_o40 : pluckerUGFast 71 20 20 9 91 0 = (300110, 5148497) := by
  apply pluckerUGFast_of_chunk hMF_o40 hsB_o40 hML_o40 hRL_o40
  rw [show 20 + 91 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o40_0]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o40_1]
  exact hPK_o40_2

-- Row win13.o41: S=52, D=71, w=20, t=20, u=9, g=12, A=77
private def cML_o41 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_o41 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem hMF_o41 : cFastB 20 20 9 91 20 20 = 120 := by decide +kernel
private theorem hsB_o41 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_o41 : buildCMid 20 20 9 91 (nmin (71 + 1) 20) 0 = cML_o41 := by decide +kernel
private theorem hRL_o41 : buildRInf 12 120 200 1 = rIL_o41 := by decide +kernel
private theorem hTS_o41 : triStatsFast 71 20 20 9 = (7440, 300110, 95230) := by decide +kernel
private theorem hTR_o41_0 : triRankChunk 52 20 20 9 72 0 0 = 115565 := by decide +kernel
private theorem hTR_o41 : triRankFastB 52 71 20 20 9 = 115565 := by
  apply triRankFastB_of_chunk
  exact hTR_o41_0
private theorem hPK_o41_0 : pluckerChunk 71 20 20 9 91 12 10 cML_o41 rIL_o41 120 40 71 0 0 = (131585, 2739746) := by decide +kernel
private theorem hPK_o41_1 : pluckerChunk 71 20 20 9 91 12 10 cML_o41 rIL_o41 120 40 31 131585 2739746 = (177242, 4763215) := by decide +kernel
private theorem hPK_o41_2 : pluckerChunk 71 20 20 9 91 12 10 cML_o41 rIL_o41 120 31 0 177242 4763215 = (177242, 4763215) := by decide +kernel
private theorem hPK_o41 : pluckerUGFast 71 20 20 9 91 12 = (177242, 4763215) := by
  apply pluckerUGFast_of_chunk hMF_o41 hsB_o41 hML_o41 hRL_o41
  rw [show 20 + 91 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o41_0]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o41_1]
  exact hPK_o41_2

private theorem oneBudget20 (h : ℕ) (hl : 2551 ≤ h) (hu : h ≤ 2700) :
    asymSurplus ⟨52, 71, 20, 20, 9, 12, 77⟩ 0 h := by
  have ht := (triStatsFast_eq 71 20 20 9).symm.trans hTS_o40
  have hr := (triRankFastB_eq 52 71 20 20 9).symm.trans hTR_o40
  have hp := (pluckerUGFast_eq 71 20 20 9 91 0 (by decide) (by decide +kernel)).symm.trans hPK_o40
  have hq := (pluckerUGFast_eq 71 20 20 9 91 12 (by decide) (by decide +kernel)).symm.trans hPK_o41
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (71 : ℕ) + 20 = 91 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win14.o42: S=52, D=71, w=20, t=20, u=9, g=0, A=70
private def cML_o42 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_o42 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem hMF_o42 : cFastB 20 20 9 91 20 20 = 120 := by decide +kernel
private theorem hsB_o42 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_o42 : buildCMid 20 20 9 91 (nmin (71 + 1) 20) 0 = cML_o42 := by decide +kernel
private theorem hRL_o42 : buildRInf 0 120 200 1 = rIL_o42 := by decide +kernel
private theorem hTS_o42 : triStatsFast 71 20 20 9 = (7440, 300110, 95230) := by decide +kernel
private theorem hTR_o42_0 : triRankChunk 52 20 20 9 72 0 0 = 115565 := by decide +kernel
private theorem hTR_o42 : triRankFastB 52 71 20 20 9 = 115565 := by
  apply triRankFastB_of_chunk
  exact hTR_o42_0
private theorem hPK_o42_0 : pluckerChunk 71 20 20 9 91 0 10 cML_o42 rIL_o42 120 40 71 0 0 = (179050, 1214463) := by decide +kernel
private theorem hPK_o42_1 : pluckerChunk 71 20 20 9 91 0 10 cML_o42 rIL_o42 120 40 31 179050 1214463 = (297450, 4988407) := by decide +kernel
private theorem hPK_o42_2 : pluckerChunk 71 20 20 9 91 0 10 cML_o42 rIL_o42 120 31 0 297450 4988407 = (300110, 5148497) := by decide +kernel
private theorem hPK_o42 : pluckerUGFast 71 20 20 9 91 0 = (300110, 5148497) := by
  apply pluckerUGFast_of_chunk hMF_o42 hsB_o42 hML_o42 hRL_o42
  rw [show 20 + 91 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o42_0]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o42_1]
  exact hPK_o42_2

-- Row win14.o43: S=52, D=71, w=20, t=20, u=9, g=12, A=70
private def cML_o43 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_o43 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem hMF_o43 : cFastB 20 20 9 91 20 20 = 120 := by decide +kernel
private theorem hsB_o43 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_o43 : buildCMid 20 20 9 91 (nmin (71 + 1) 20) 0 = cML_o43 := by decide +kernel
private theorem hRL_o43 : buildRInf 12 120 200 1 = rIL_o43 := by decide +kernel
private theorem hTS_o43 : triStatsFast 71 20 20 9 = (7440, 300110, 95230) := by decide +kernel
private theorem hTR_o43_0 : triRankChunk 52 20 20 9 72 0 0 = 115565 := by decide +kernel
private theorem hTR_o43 : triRankFastB 52 71 20 20 9 = 115565 := by
  apply triRankFastB_of_chunk
  exact hTR_o43_0
private theorem hPK_o43_0 : pluckerChunk 71 20 20 9 91 12 10 cML_o43 rIL_o43 120 40 71 0 0 = (131585, 2739746) := by decide +kernel
private theorem hPK_o43_1 : pluckerChunk 71 20 20 9 91 12 10 cML_o43 rIL_o43 120 40 31 131585 2739746 = (177242, 4763215) := by decide +kernel
private theorem hPK_o43_2 : pluckerChunk 71 20 20 9 91 12 10 cML_o43 rIL_o43 120 31 0 177242 4763215 = (177242, 4763215) := by decide +kernel
private theorem hPK_o43 : pluckerUGFast 71 20 20 9 91 12 = (177242, 4763215) := by
  apply pluckerUGFast_of_chunk hMF_o43 hsB_o43 hML_o43 hRL_o43
  rw [show 20 + 91 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o43_0]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o43_1]
  exact hPK_o43_2

private theorem oneBudget21 (h : ℕ) (hl : 2701 ≤ h) (hu : h ≤ 2830) :
    asymSurplus ⟨52, 71, 20, 20, 9, 12, 70⟩ 0 h := by
  have ht := (triStatsFast_eq 71 20 20 9).symm.trans hTS_o42
  have hr := (triRankFastB_eq 52 71 20 20 9).symm.trans hTR_o42
  have hp := (pluckerUGFast_eq 71 20 20 9 91 0 (by decide) (by decide +kernel)).symm.trans hPK_o42
  have hq := (pluckerUGFast_eq 71 20 20 9 91 12 (by decide) (by decide +kernel)).symm.trans hPK_o43
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (71 : ℕ) + 20 = 91 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win15.o44: S=52, D=71, w=21, t=21, u=10, g=0, A=83
private def cML_o44 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 87, 96, 104, 111, 117, 122, 126, 129, 131]
private def rIL_o44 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem hMF_o44 : cFastB 21 21 10 92 21 21 = 132 := by decide +kernel
private theorem hsB_o44 : Nat.sqrt 132 = 11 := by decide +kernel
private theorem hML_o44 : buildCMid 21 21 10 92 (nmin (71 + 1) 21) 0 = cML_o44 := by decide +kernel
private theorem hRL_o44 : buildRInf 0 132 200 1 = rIL_o44 := by decide +kernel
private theorem hTS_o44 : triStatsFast 71 21 21 10 = (8118, 329362, 109406) := by decide +kernel
private theorem hTR_o44_0 : triRankChunk 52 21 21 10 72 0 0 = 125069 := by decide +kernel
private theorem hTR_o44 : triRankFastB 52 71 21 21 10 = 125069 := by
  apply triRankFastB_of_chunk
  exact hTR_o44_0
private theorem hPK_o44_0 : pluckerChunk 71 21 21 10 92 0 11 cML_o44 rIL_o44 132 40 73 0 0 = (191819, 1232754) := by decide +kernel
private theorem hPK_o44_1 : pluckerChunk 71 21 21 10 92 0 11 cML_o44 rIL_o44 132 40 33 191819 1232754 = (325778, 5358373) := by decide +kernel
private theorem hPK_o44_2 : pluckerChunk 71 21 21 10 92 0 11 cML_o44 rIL_o44 132 33 0 325778 5358373 = (329362, 5570596) := by decide +kernel
private theorem hPK_o44 : pluckerUGFast 71 21 21 10 92 0 = (329362, 5570596) := by
  apply pluckerUGFast_of_chunk hMF_o44 hsB_o44 hML_o44 hRL_o44
  rw [show 21 + 92 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o44_0]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o44_1]
  exact hPK_o44_2

-- Row win15.o45: S=52, D=71, w=21, t=21, u=10, g=16, A=83
private def cML_o45 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 87, 96, 104, 111, 117, 122, 126, 129, 131]
private def rIL_o45 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127]
private theorem hMF_o45 : cFastB 21 21 10 92 21 21 = 132 := by decide +kernel
private theorem hsB_o45 : Nat.sqrt 132 = 11 := by decide +kernel
private theorem hML_o45 : buildCMid 21 21 10 92 (nmin (71 + 1) 21) 0 = cML_o45 := by decide +kernel
private theorem hRL_o45 : buildRInf 16 132 200 1 = rIL_o45 := by decide +kernel
private theorem hTS_o45 : triStatsFast 71 21 21 10 = (8118, 329362, 109406) := by decide +kernel
private theorem hTR_o45_0 : triRankChunk 52 21 21 10 72 0 0 = 125069 := by decide +kernel
private theorem hTR_o45 : triRankFastB 52 71 21 21 10 = 125069 := by
  apply triRankFastB_of_chunk
  exact hTR_o45_0
private theorem hPK_o45_0 : pluckerChunk 71 21 21 10 92 16 11 cML_o45 rIL_o45 132 40 73 0 0 = (127280, 3099141) := by decide +kernel
private theorem hPK_o45_1 : pluckerChunk 71 21 21 10 92 16 11 cML_o45 rIL_o45 132 40 33 127280 3099141 = (165409, 4866589) := by decide +kernel
private theorem hPK_o45_2 : pluckerChunk 71 21 21 10 92 16 11 cML_o45 rIL_o45 132 33 0 165409 4866589 = (165409, 4866589) := by decide +kernel
private theorem hPK_o45 : pluckerUGFast 71 21 21 10 92 16 = (165409, 4866589) := by
  apply pluckerUGFast_of_chunk hMF_o45 hsB_o45 hML_o45 hRL_o45
  rw [show 21 + 92 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o45_0]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o45_1]
  exact hPK_o45_2

private theorem oneBudget22 (h : ℕ) (hl : 2831 ≤ h) (hu : h ≤ 2960) :
    asymSurplus ⟨52, 71, 21, 21, 10, 16, 83⟩ 0 h := by
  have ht := (triStatsFast_eq 71 21 21 10).symm.trans hTS_o44
  have hr := (triRankFastB_eq 52 71 21 21 10).symm.trans hTR_o44
  have hp := (pluckerUGFast_eq 71 21 21 10 92 0 (by decide) (by decide +kernel)).symm.trans hPK_o44
  have hq := (pluckerUGFast_eq 71 21 21 10 92 16 (by decide) (by decide +kernel)).symm.trans hPK_o45
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (71 : ℕ) + 21 = 92 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win16.o46: S=49, D=67, w=20, t=20, u=9, g=0, A=96
private def cML_o46 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_o46 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem hMF_o46 : cFastB 20 20 9 87 20 20 = 120 := by decide +kernel
private theorem hsB_o46 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_o46 : buildCMid 20 20 9 87 (nmin (67 + 1) 20) 0 = cML_o46 := by decide +kernel
private theorem hRL_o46 : buildRInf 0 120 200 1 = rIL_o46 := by decide +kernel
private theorem hTS_o46 : triStatsFast 67 20 20 9 = (6960, 266750, 88930) := by decide +kernel
private theorem hTR_o46_0 : triRankChunk 49 20 20 9 68 0 0 = 100804 := by decide +kernel
private theorem hTR_o46 : triRankFastB 49 67 20 20 9 = 100804 := by
  apply triRankFastB_of_chunk
  exact hTR_o46_0
private theorem hPK_o46_0 : pluckerChunk 67 20 20 9 87 0 10 cML_o46 rIL_o46 120 40 67 0 0 = (166150, 1121183) := by decide +kernel
private theorem hPK_o46_1 : pluckerChunk 67 20 20 9 87 0 10 cML_o46 rIL_o46 120 40 27 166150 1121183 = (265934, 4210079) := by decide +kernel
private theorem hPK_o46_2 : pluckerChunk 67 20 20 9 87 0 10 cML_o46 rIL_o46 120 27 0 265934 4210079 = (266750, 4258557) := by decide +kernel
private theorem hPK_o46 : pluckerUGFast 67 20 20 9 87 0 = (266750, 4258557) := by
  apply pluckerUGFast_of_chunk hMF_o46 hsB_o46 hML_o46 hRL_o46
  rw [show 20 + 87 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o46_0]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o46_1]
  exact hPK_o46_2

-- Row win16.o47: S=49, D=67, w=20, t=20, u=9, g=16, A=96
private def cML_o47 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_o47 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem hMF_o47 : cFastB 20 20 9 87 20 20 = 120 := by decide +kernel
private theorem hsB_o47 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_o47 : buildCMid 20 20 9 87 (nmin (67 + 1) 20) 0 = cML_o47 := by decide +kernel
private theorem hRL_o47 : buildRInf 16 120 200 1 = rIL_o47 := by decide +kernel
private theorem hTS_o47 : triStatsFast 67 20 20 9 = (6960, 266750, 88930) := by decide +kernel
private theorem hTR_o47_0 : triRankChunk 49 20 20 9 68 0 0 = 100804 := by decide +kernel
private theorem hTR_o47 : triRankFastB 49 67 20 20 9 = 100804 := by
  apply triRankFastB_of_chunk
  exact hTR_o47_0
private theorem hPK_o47_0 : pluckerChunk 67 20 20 9 87 16 10 cML_o47 rIL_o47 120 40 67 0 0 = (105785, 2596606) := by decide +kernel
private theorem hPK_o47_1 : pluckerChunk 67 20 20 9 87 16 10 cML_o47 rIL_o47 120 40 27 105785 2596606 = (128954, 3659671) := by decide +kernel
private theorem hPK_o47_2 : pluckerChunk 67 20 20 9 87 16 10 cML_o47 rIL_o47 120 27 0 128954 3659671 = (128954, 3659671) := by decide +kernel
private theorem hPK_o47 : pluckerUGFast 67 20 20 9 87 16 = (128954, 3659671) := by
  apply pluckerUGFast_of_chunk hMF_o47 hsB_o47 hML_o47 hRL_o47
  rw [show 20 + 87 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o47_0]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o47_1]
  exact hPK_o47_2

private theorem oneBudget23 (h : ℕ) (hl : 2961 ≤ h) (hu : h ≤ 3080) :
    asymSurplus ⟨49, 67, 20, 20, 9, 16, 96⟩ 0 h := by
  have ht := (triStatsFast_eq 67 20 20 9).symm.trans hTS_o46
  have hr := (triRankFastB_eq 49 67 20 20 9).symm.trans hTR_o46
  have hp := (pluckerUGFast_eq 67 20 20 9 87 0 (by decide) (by decide +kernel)).symm.trans hPK_o46
  have hq := (pluckerUGFast_eq 67 20 20 9 87 16 (by decide) (by decide +kernel)).symm.trans hPK_o47
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (67 : ℕ) + 20 = 87 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win17.o48: S=49, D=67, w=19, t=19, u=8, g=0, A=100
private def cML_o48 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_o48 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100]
private theorem hMF_o48 : cFastB 19 19 8 86 19 19 = 108 := by decide +kernel
private theorem hsB_o48 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem hML_o48 : buildCMid 19 19 8 86 (nmin (67 + 1) 19) 0 = cML_o48 := by decide +kernel
private theorem hRL_o48 : buildRInf 0 108 200 1 = rIL_o48 := by decide +kernel
private theorem hTS_o48 : triStatsFast 67 19 19 8 = (6318, 240660, 76266) := by decide +kernel
private theorem hTR_o48_0 : triRankChunk 49 19 19 8 68 0 0 = 92304 := by decide +kernel
private theorem hTR_o48 : triRankFastB 49 67 19 19 8 = 92304 := by
  apply triRankFastB_of_chunk
  exact hTR_o48_0
private theorem hPK_o48_0 : pluckerChunk 67 19 19 8 86 0 10 cML_o48 rIL_o48 108 40 65 0 0 = (153445, 1096329) := by decide +kernel
private theorem hPK_o48_1 : pluckerChunk 67 19 19 8 86 0 10 cML_o48 rIL_o48 108 40 25 153445 1096329 = (240109, 3870496) := by decide +kernel
private theorem hPK_o48_2 : pluckerChunk 67 19 19 8 86 0 10 cML_o48 rIL_o48 108 25 0 240109 3870496 = (240603, 3900388) := by decide +kernel
private theorem hPK_o48 : pluckerUGFast 67 19 19 8 86 0 = (240603, 3900388) := by
  apply pluckerUGFast_of_chunk hMF_o48 hsB_o48 hML_o48 hRL_o48
  rw [show 19 + 86 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o48_0]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o48_1]
  exact hPK_o48_2

-- Row win17.o49: S=49, D=67, w=19, t=19, u=8, g=16, A=100
private def cML_o49 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_o49 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91]
private theorem hMF_o49 : cFastB 19 19 8 86 19 19 = 108 := by decide +kernel
private theorem hsB_o49 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem hML_o49 : buildCMid 19 19 8 86 (nmin (67 + 1) 19) 0 = cML_o49 := by decide +kernel
private theorem hRL_o49 : buildRInf 16 108 200 1 = rIL_o49 := by decide +kernel
private theorem hTS_o49 : triStatsFast 67 19 19 8 = (6318, 240660, 76266) := by decide +kernel
private theorem hTR_o49_0 : triRankChunk 49 19 19 8 68 0 0 = 92304 := by decide +kernel
private theorem hTR_o49 : triRankFastB 49 67 19 19 8 = 92304 := by
  apply triRankFastB_of_chunk
  exact hTR_o49_0
private theorem hPK_o49_0 : pluckerChunk 67 19 19 8 86 16 10 cML_o49 rIL_o49 108 40 65 0 0 = (97605, 2430850) := by decide +kernel
private theorem hPK_o49_1 : pluckerChunk 67 19 19 8 86 16 10 cML_o49 rIL_o49 108 40 25 97605 2430850 = (117462, 3357074) := by decide +kernel
private theorem hPK_o49_2 : pluckerChunk 67 19 19 8 86 16 10 cML_o49 rIL_o49 108 25 0 117462 3357074 = (117462, 3357074) := by decide +kernel
private theorem hPK_o49 : pluckerUGFast 67 19 19 8 86 16 = (117462, 3357074) := by
  apply pluckerUGFast_of_chunk hMF_o49 hsB_o49 hML_o49 hRL_o49
  rw [show 19 + 86 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o49_0]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o49_1]
  exact hPK_o49_2

private theorem oneBudget24 (h : ℕ) (hl : 3081 ≤ h) (hu : h ≤ 3200) :
    asymSurplus ⟨49, 67, 19, 19, 8, 16, 100⟩ 0 h := by
  have ht := (triStatsFast_eq 67 19 19 8).symm.trans hTS_o48
  have hr := (triRankFastB_eq 49 67 19 19 8).symm.trans hTR_o48
  have hp := (pluckerUGFast_eq 67 19 19 8 86 0 (by decide) (by decide +kernel)).symm.trans hPK_o48
  have hq := (pluckerUGFast_eq 67 19 19 8 86 16 (by decide) (by decide +kernel)).symm.trans hPK_o49
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (67 : ℕ) + 19 = 86 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win18.o50: S=48, D=65, w=19, t=19, u=9, g=1, A=89
private def cML_o50 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 74, 82, 89, 95, 100, 104, 107, 109]
private def rIL_o50 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem hMF_o50 : cFastB 19 19 9 84 19 19 = 110 := by decide +kernel
private theorem hsB_o50 : Nat.sqrt 110 = 10 := by decide +kernel
private theorem hML_o50 : buildCMid 19 19 9 84 (nmin (65 + 1) 19) 0 = cML_o50 := by decide +kernel
private theorem hRL_o50 : buildRInf 1 110 200 1 = rIL_o50 := by decide +kernel
private theorem hTS_o50 : triStatsFast 65 19 19 9 = (6215, 230505, 75680) := by decide +kernel
private theorem hTR_o50_0 : triRankChunk 48 19 19 9 66 0 0 = 89649 := by decide +kernel
private theorem hTR_o50 : triRankFastB 48 65 19 19 9 = 89649 := by
  apply triRankFastB_of_chunk
  exact hTR_o50_0
private theorem hPK_o50_0 : pluckerChunk 65 19 19 9 84 1 10 cML_o50 rIL_o50 110 40 63 0 0 = (144533, 1248508) := by decide +kernel
private theorem hPK_o50_1 : pluckerChunk 65 19 19 9 84 1 10 cML_o50 rIL_o50 110 40 23 144533 1248508 = (215089, 3584563) := by decide +kernel
private theorem hPK_o50_2 : pluckerChunk 65 19 19 9 84 1 10 cML_o50 rIL_o50 110 23 0 215089 3584563 = (215108, 3585760) := by decide +kernel
private theorem hPK_o50 : pluckerUGFast 65 19 19 9 84 1 = (215108, 3585760) := by
  apply pluckerUGFast_of_chunk hMF_o50 hsB_o50 hML_o50 hRL_o50
  rw [show 19 + 84 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o50_0]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o50_1]
  exact hPK_o50_2

-- Row win18.o51: S=48, D=65, w=19, t=19, u=9, g=12, A=89
private def cML_o51 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 74, 82, 89, 95, 100, 104, 107, 109]
private def rIL_o51 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem hMF_o51 : cFastB 19 19 9 84 19 19 = 110 := by decide +kernel
private theorem hsB_o51 : Nat.sqrt 110 = 10 := by decide +kernel
private theorem hML_o51 : buildCMid 19 19 9 84 (nmin (65 + 1) 19) 0 = cML_o51 := by decide +kernel
private theorem hRL_o51 : buildRInf 12 110 200 1 = rIL_o51 := by decide +kernel
private theorem hTS_o51 : triStatsFast 65 19 19 9 = (6215, 230505, 75680) := by decide +kernel
private theorem hTR_o51_0 : triRankChunk 48 19 19 9 66 0 0 = 89649 := by decide +kernel
private theorem hTR_o51 : triRankFastB 48 65 19 19 9 = 89649 := by
  apply triRankFastB_of_chunk
  exact hTR_o51_0
private theorem hPK_o51_0 : pluckerChunk 65 19 19 9 84 12 10 cML_o51 rIL_o51 110 40 63 0 0 = (105130, 2204536) := by decide +kernel
private theorem hPK_o51_1 : pluckerChunk 65 19 19 9 84 12 10 cML_o51 rIL_o51 110 40 23 105130 2204536 = (129951, 3275949) := by decide +kernel
private theorem hPK_o51_2 : pluckerChunk 65 19 19 9 84 12 10 cML_o51 rIL_o51 110 23 0 129951 3275949 = (129951, 3275949) := by decide +kernel
private theorem hPK_o51 : pluckerUGFast 65 19 19 9 84 12 = (129951, 3275949) := by
  apply pluckerUGFast_of_chunk hMF_o51 hsB_o51 hML_o51 hRL_o51
  rw [show 19 + 84 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o51_0]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o51_1]
  exact hPK_o51_2

private theorem oneBudget25 (h : ℕ) (hl : 3201 ≤ h) (hu : h ≤ 3300) :
    asymSurplus ⟨48, 65, 19, 19, 9, 12, 89⟩ 1 h := by
  have ht := (triStatsFast_eq 65 19 19 9).symm.trans hTS_o50
  have hr := (triRankFastB_eq 48 65 19 19 9).symm.trans hTR_o50
  have hp := (pluckerUGFast_eq 65 19 19 9 84 1 (by decide) (by decide +kernel)).symm.trans hPK_o50
  have hq := (pluckerUGFast_eq 65 19 19 9 84 12 (by decide) (by decide +kernel)).symm.trans hPK_o51
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (65 : ℕ) + 19 = 84 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win19.o52: S=48, D=65, w=19, t=19, u=9, g=1, A=84
private def cML_o52 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 74, 82, 89, 95, 100, 104, 107, 109]
private def rIL_o52 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem hMF_o52 : cFastB 19 19 9 84 19 19 = 110 := by decide +kernel
private theorem hsB_o52 : Nat.sqrt 110 = 10 := by decide +kernel
private theorem hML_o52 : buildCMid 19 19 9 84 (nmin (65 + 1) 19) 0 = cML_o52 := by decide +kernel
private theorem hRL_o52 : buildRInf 1 110 200 1 = rIL_o52 := by decide +kernel
private theorem hTS_o52 : triStatsFast 65 19 19 9 = (6215, 230505, 75680) := by decide +kernel
private theorem hTR_o52_0 : triRankChunk 48 19 19 9 66 0 0 = 89649 := by decide +kernel
private theorem hTR_o52 : triRankFastB 48 65 19 19 9 = 89649 := by
  apply triRankFastB_of_chunk
  exact hTR_o52_0
private theorem hPK_o52_0 : pluckerChunk 65 19 19 9 84 1 10 cML_o52 rIL_o52 110 40 63 0 0 = (144533, 1248508) := by decide +kernel
private theorem hPK_o52_1 : pluckerChunk 65 19 19 9 84 1 10 cML_o52 rIL_o52 110 40 23 144533 1248508 = (215089, 3584563) := by decide +kernel
private theorem hPK_o52_2 : pluckerChunk 65 19 19 9 84 1 10 cML_o52 rIL_o52 110 23 0 215089 3584563 = (215108, 3585760) := by decide +kernel
private theorem hPK_o52 : pluckerUGFast 65 19 19 9 84 1 = (215108, 3585760) := by
  apply pluckerUGFast_of_chunk hMF_o52 hsB_o52 hML_o52 hRL_o52
  rw [show 19 + 84 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o52_0]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o52_1]
  exact hPK_o52_2

-- Row win19.o53: S=48, D=65, w=19, t=19, u=9, g=12, A=84
private def cML_o53 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 74, 82, 89, 95, 100, 104, 107, 109]
private def rIL_o53 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem hMF_o53 : cFastB 19 19 9 84 19 19 = 110 := by decide +kernel
private theorem hsB_o53 : Nat.sqrt 110 = 10 := by decide +kernel
private theorem hML_o53 : buildCMid 19 19 9 84 (nmin (65 + 1) 19) 0 = cML_o53 := by decide +kernel
private theorem hRL_o53 : buildRInf 12 110 200 1 = rIL_o53 := by decide +kernel
private theorem hTS_o53 : triStatsFast 65 19 19 9 = (6215, 230505, 75680) := by decide +kernel
private theorem hTR_o53_0 : triRankChunk 48 19 19 9 66 0 0 = 89649 := by decide +kernel
private theorem hTR_o53 : triRankFastB 48 65 19 19 9 = 89649 := by
  apply triRankFastB_of_chunk
  exact hTR_o53_0
private theorem hPK_o53_0 : pluckerChunk 65 19 19 9 84 12 10 cML_o53 rIL_o53 110 40 63 0 0 = (105130, 2204536) := by decide +kernel
private theorem hPK_o53_1 : pluckerChunk 65 19 19 9 84 12 10 cML_o53 rIL_o53 110 40 23 105130 2204536 = (129951, 3275949) := by decide +kernel
private theorem hPK_o53_2 : pluckerChunk 65 19 19 9 84 12 10 cML_o53 rIL_o53 110 23 0 129951 3275949 = (129951, 3275949) := by decide +kernel
private theorem hPK_o53 : pluckerUGFast 65 19 19 9 84 12 = (129951, 3275949) := by
  apply pluckerUGFast_of_chunk hMF_o53 hsB_o53 hML_o53 hRL_o53
  rw [show 19 + 84 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o53_0]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o53_1]
  exact hPK_o53_2

private theorem oneBudget26 (h : ℕ) (hl : 3301 ≤ h) (hu : h ≤ 3375) :
    asymSurplus ⟨48, 65, 19, 19, 9, 12, 84⟩ 1 h := by
  have ht := (triStatsFast_eq 65 19 19 9).symm.trans hTS_o52
  have hr := (triRankFastB_eq 48 65 19 19 9).symm.trans hTR_o52
  have hp := (pluckerUGFast_eq 65 19 19 9 84 1 (by decide) (by decide +kernel)).symm.trans hPK_o52
  have hq := (pluckerUGFast_eq 65 19 19 9 84 12 (by decide) (by decide +kernel)).symm.trans hPK_o53
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (65 : ℕ) + 19 = 84 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win20.o54: S=49, D=67, w=19, t=19, u=8, g=1, A=86
private def cML_o54 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_o54 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem hMF_o54 : cFastB 19 19 8 86 19 19 = 108 := by decide +kernel
private theorem hsB_o54 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem hML_o54 : buildCMid 19 19 8 86 (nmin (67 + 1) 19) 0 = cML_o54 := by decide +kernel
private theorem hRL_o54 : buildRInf 1 108 200 1 = rIL_o54 := by decide +kernel
private theorem hTS_o54 : triStatsFast 67 19 19 8 = (6318, 240660, 76266) := by decide +kernel
private theorem hTR_o54_0 : triRankChunk 49 19 19 8 68 0 0 = 92304 := by decide +kernel
private theorem hTR_o54 : triRankFastB 49 67 19 19 8 = 92304 := by
  apply triRankFastB_of_chunk
  exact hTR_o54_0
private theorem hPK_o54_0 : pluckerChunk 67 19 19 8 86 1 10 cML_o54 rIL_o54 108 40 65 0 0 = (148281, 1293898) := by decide +kernel
private theorem hPK_o54_1 : pluckerChunk 67 19 19 8 86 1 10 cML_o54 rIL_o54 108 40 25 148281 1293898 = (224801, 3882381) := by decide +kernel
private theorem hPK_o54_2 : pluckerChunk 67 19 19 8 86 1 10 cML_o54 rIL_o54 108 25 0 224801 3882381 = (224910, 3889254) := by decide +kernel
private theorem hPK_o54 : pluckerUGFast 67 19 19 8 86 1 = (224910, 3889254) := by
  apply pluckerUGFast_of_chunk hMF_o54 hsB_o54 hML_o54 hRL_o54
  rw [show 19 + 86 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o54_0]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o54_1]
  exact hPK_o54_2

-- Row win20.o55: S=49, D=67, w=19, t=19, u=8, g=13, A=86
private def cML_o55 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_o55 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91]
private theorem hMF_o55 : cFastB 19 19 8 86 19 19 = 108 := by decide +kernel
private theorem hsB_o55 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem hML_o55 : buildCMid 19 19 8 86 (nmin (67 + 1) 19) 0 = cML_o55 := by decide +kernel
private theorem hRL_o55 : buildRInf 13 108 200 1 = rIL_o55 := by decide +kernel
private theorem hTS_o55 : triStatsFast 67 19 19 8 = (6318, 240660, 76266) := by decide +kernel
private theorem hTR_o55_0 : triRankChunk 49 19 19 8 68 0 0 = 92304 := by decide +kernel
private theorem hTR_o55 : triRankFastB 49 67 19 19 8 = 92304 := by
  apply triRankFastB_of_chunk
  exact hTR_o55_0
private theorem hPK_o55_0 : pluckerChunk 67 19 19 8 86 13 10 cML_o55 rIL_o55 108 40 65 0 0 = (106551, 2347744) := by decide +kernel
private theorem hPK_o55_1 : pluckerChunk 67 19 19 8 86 13 10 cML_o55 rIL_o55 108 40 25 106551 2347744 = (133041, 3527696) := by decide +kernel
private theorem hPK_o55_2 : pluckerChunk 67 19 19 8 86 13 10 cML_o55 rIL_o55 108 25 0 133041 3527696 = (133041, 3527696) := by decide +kernel
private theorem hPK_o55 : pluckerUGFast 67 19 19 8 86 13 = (133041, 3527696) := by
  apply pluckerUGFast_of_chunk hMF_o55 hsB_o55 hML_o55 hRL_o55
  rw [show 19 + 86 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o55_0]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o55_1]
  exact hPK_o55_2

private theorem oneBudget27 (h : ℕ) (hl : 3376 ≤ h) (hu : h ≤ 3450) :
    asymSurplus ⟨49, 67, 19, 19, 8, 13, 86⟩ 1 h := by
  have ht := (triStatsFast_eq 67 19 19 8).symm.trans hTS_o54
  have hr := (triRankFastB_eq 49 67 19 19 8).symm.trans hTR_o54
  have hp := (pluckerUGFast_eq 67 19 19 8 86 1 (by decide) (by decide +kernel)).symm.trans hPK_o54
  have hq := (pluckerUGFast_eq 67 19 19 8 86 13 (by decide) (by decide +kernel)).symm.trans hPK_o55
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (67 : ℕ) + 19 = 86 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win21.o56: S=47, D=64, w=19, t=19, u=9, g=1, A=90
private def cML_o56 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 74, 82, 89, 95, 100, 104, 107, 109]
private def rIL_o56 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem hMF_o56 : cFastB 19 19 9 83 19 19 = 110 := by decide +kernel
private theorem hsB_o56 : Nat.sqrt 110 = 10 := by decide +kernel
private theorem hML_o56 : buildCMid 19 19 9 83 (nmin (64 + 1) 19) 0 = cML_o56 := by decide +kernel
private theorem hRL_o56 : buildRInf 1 110 200 1 = rIL_o56 := by decide +kernel
private theorem hTS_o56 : triStatsFast 64 19 19 9 = (6105, 223355, 74305) := by decide +kernel
private theorem hTR_o56_0 : triRankChunk 47 19 19 9 65 0 0 = 85414 := by decide +kernel
private theorem hTR_o56 : triRankFastB 47 64 19 19 9 = 85414 := by
  apply triRankFastB_of_chunk
  exact hTR_o56_0
private theorem hPK_o56_0 : pluckerChunk 64 19 19 9 83 1 10 cML_o56 rIL_o56 110 40 62 0 0 = (141508, 1220121) := by decide +kernel
private theorem hPK_o56_1 : pluckerChunk 64 19 19 9 83 1 10 cML_o56 rIL_o56 110 40 22 141508 1220121 = (208228, 3407926) := by decide +kernel
private theorem hPK_o56_2 : pluckerChunk 64 19 19 9 83 1 10 cML_o56 rIL_o56 110 22 0 208228 3407926 = (208231, 3408116) := by decide +kernel
private theorem hPK_o56 : pluckerUGFast 64 19 19 9 83 1 = (208231, 3408116) := by
  apply pluckerUGFast_of_chunk hMF_o56 hsB_o56 hML_o56 hRL_o56
  rw [show 19 + 83 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o56_0]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o56_1]
  exact hPK_o56_2

-- Row win21.o57: S=47, D=64, w=19, t=19, u=9, g=13, A=90
private def cML_o57 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 74, 82, 89, 95, 100, 104, 107, 109]
private def rIL_o57 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem hMF_o57 : cFastB 19 19 9 83 19 19 = 110 := by decide +kernel
private theorem hsB_o57 : Nat.sqrt 110 = 10 := by decide +kernel
private theorem hML_o57 : buildCMid 19 19 9 83 (nmin (64 + 1) 19) 0 = cML_o57 := by decide +kernel
private theorem hRL_o57 : buildRInf 13 110 200 1 = rIL_o57 := by decide +kernel
private theorem hTS_o57 : triStatsFast 64 19 19 9 = (6105, 223355, 74305) := by decide +kernel
private theorem hTR_o57_0 : triRankChunk 47 19 19 9 65 0 0 = 85414 := by decide +kernel
private theorem hTR_o57 : triRankFastB 47 64 19 19 9 = 85414 := by
  apply triRankFastB_of_chunk
  exact hTR_o57_0
private theorem hPK_o57_0 : pluckerChunk 64 19 19 9 83 13 10 cML_o57 rIL_o57 110 40 62 0 0 = (99080, 2168036) := by decide +kernel
private theorem hPK_o57_1 : pluckerChunk 64 19 19 9 83 13 10 cML_o57 rIL_o57 110 40 22 99080 2168036 = (119489, 3057203) := by decide +kernel
private theorem hPK_o57_2 : pluckerChunk 64 19 19 9 83 13 10 cML_o57 rIL_o57 110 22 0 119489 3057203 = (119489, 3057203) := by decide +kernel
private theorem hPK_o57 : pluckerUGFast 64 19 19 9 83 13 = (119489, 3057203) := by
  apply pluckerUGFast_of_chunk hMF_o57 hsB_o57 hML_o57 hRL_o57
  rw [show 19 + 83 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o57_0]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o57_1]
  exact hPK_o57_2

private theorem oneBudget28 (h : ℕ) (hl : 3451 ≤ h) (hu : h ≤ 3510) :
    asymSurplus ⟨47, 64, 19, 19, 9, 13, 90⟩ 1 h := by
  have ht := (triStatsFast_eq 64 19 19 9).symm.trans hTS_o56
  have hr := (triRankFastB_eq 47 64 19 19 9).symm.trans hTR_o56
  have hp := (pluckerUGFast_eq 64 19 19 9 83 1 (by decide) (by decide +kernel)).symm.trans hPK_o56
  have hq := (pluckerUGFast_eq 64 19 19 9 83 13 (by decide) (by decide +kernel)).symm.trans hPK_o57
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (64 : ℕ) + 19 = 83 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win22.o58: S=50, D=68, w=20, t=20, u=9, g=2, A=97
private def cML_o58 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_o58 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112]
private theorem hMF_o58 : cFastB 20 20 9 88 20 20 = 120 := by decide +kernel
private theorem hsB_o58 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_o58 : buildCMid 20 20 9 88 (nmin (68 + 1) 20) 0 = cML_o58 := by decide +kernel
private theorem hRL_o58 : buildRInf 2 120 200 1 = rIL_o58 := by decide +kernel
private theorem hTS_o58 : triStatsFast 68 20 20 9 = (7080, 274910, 90505) := by decide +kernel
private theorem hTR_o58_0 : triRankChunk 50 20 20 9 69 0 0 = 105604 := by decide +kernel
private theorem hTR_o58 : triRankFastB 50 68 20 20 9 = 105604 := by
  apply triRankFastB_of_chunk
  exact hTR_o58_0
private theorem hPK_o58_0 : pluckerChunk 68 20 20 9 88 2 10 cML_o58 rIL_o58 120 40 68 0 0 = (158930, 1548809) := by decide +kernel
private theorem hPK_o58_1 : pluckerChunk 68 20 20 9 88 2 10 cML_o58 rIL_o58 120 40 28 158930 1548809 = (242176, 4433419) := by decide +kernel
private theorem hPK_o58_2 : pluckerChunk 68 20 20 9 88 2 10 cML_o58 rIL_o58 120 28 0 242176 4433419 = (242267, 4439270) := by decide +kernel
private theorem hPK_o58 : pluckerUGFast 68 20 20 9 88 2 = (242267, 4439270) := by
  apply pluckerUGFast_of_chunk hMF_o58 hsB_o58 hML_o58 hRL_o58
  rw [show 20 + 88 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o58_0]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o58_1]
  exact hPK_o58_2

-- Row win22.o59: S=50, D=68, w=20, t=20, u=9, g=13, A=97
private def cML_o59 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_o59 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem hMF_o59 : cFastB 20 20 9 88 20 20 = 120 := by decide +kernel
private theorem hsB_o59 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_o59 : buildCMid 20 20 9 88 (nmin (68 + 1) 20) 0 = cML_o59 := by decide +kernel
private theorem hRL_o59 : buildRInf 13 120 200 1 = rIL_o59 := by decide +kernel
private theorem hTS_o59 : triStatsFast 68 20 20 9 = (7080, 274910, 90505) := by decide +kernel
private theorem hTR_o59_0 : triRankChunk 50 20 20 9 69 0 0 = 105604 := by decide +kernel
private theorem hTR_o59 : triRankFastB 50 68 20 20 9 = 105604 := by
  apply triRankFastB_of_chunk
  exact hTR_o59_0
private theorem hPK_o59_0 : pluckerChunk 68 20 20 9 88 13 10 cML_o59 rIL_o59 120 40 68 0 0 = (118685, 2575291) := by decide +kernel
private theorem hPK_o59_1 : pluckerChunk 68 20 20 9 88 13 10 cML_o59 rIL_o59 120 40 28 118685 2575291 = (152138, 4049993) := by decide +kernel
private theorem hPK_o59_2 : pluckerChunk 68 20 20 9 88 13 10 cML_o59 rIL_o59 120 28 0 152138 4049993 = (152138, 4049993) := by decide +kernel
private theorem hPK_o59 : pluckerUGFast 68 20 20 9 88 13 = (152138, 4049993) := by
  apply pluckerUGFast_of_chunk hMF_o59 hsB_o59 hML_o59 hRL_o59
  rw [show 20 + 88 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o59_0]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o59_1]
  exact hPK_o59_2

private theorem oneBudget29 (h : ℕ) (hl : 3511 ≤ h) (hu : h ≤ 3549) :
    asymSurplus ⟨50, 68, 20, 20, 9, 13, 97⟩ 2 h := by
  have ht := (triStatsFast_eq 68 20 20 9).symm.trans hTS_o58
  have hr := (triRankFastB_eq 50 68 20 20 9).symm.trans hTR_o58
  have hp := (pluckerUGFast_eq 68 20 20 9 88 2 (by decide) (by decide +kernel)).symm.trans hPK_o58
  have hq := (pluckerUGFast_eq 68 20 20 9 88 13 (by decide) (by decide +kernel)).symm.trans hPK_o59
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (68 : ℕ) + 20 = 88 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win23.o60: S=45, D=62, w=17, t=17, u=8, g=1, A=103
private def cML_o60 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 62, 69, 75, 80, 84, 87, 89]
private def rIL_o60 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem hMF_o60 : cFastB 17 17 8 79 17 17 = 90 := by decide +kernel
private theorem hsB_o60 : Nat.sqrt 90 = 9 := by decide +kernel
private theorem hML_o60 : buildCMid 17 17 8 79 (nmin (62 + 1) 17) 0 = cML_o60 := by decide +kernel
private theorem hRL_o60 : buildRInf 1 90 200 1 = rIL_o60 := by decide +kernel
private theorem hTS_o60 : triStatsFast 62 17 17 8 = (4905, 172230, 53430) := by decide +kernel
private theorem hTR_o60_0 : triRankChunk 45 17 17 8 63 0 0 = 65610 := by decide +kernel
private theorem hTR_o60 : triRankFastB 45 62 17 17 8 = 65610 := by
  apply triRankFastB_of_chunk
  exact hTR_o60_0
private theorem hPK_o60_0 : pluckerChunk 62 17 17 8 79 1 9 cML_o60 rIL_o60 90 40 56 0 0 = (115641, 1090313) := by decide +kernel
private theorem hPK_o60_1 : pluckerChunk 62 17 17 8 79 1 9 cML_o60 rIL_o60 90 40 16 115641 1090313 = (160319, 2607398) := by decide +kernel
private theorem hPK_o60_2 : pluckerChunk 62 17 17 8 79 1 9 cML_o60 rIL_o60 90 16 0 160319 2607398 = (160319, 2607398) := by decide +kernel
private theorem hPK_o60 : pluckerUGFast 62 17 17 8 79 1 = (160319, 2607398) := by
  apply pluckerUGFast_of_chunk hMF_o60 hsB_o60 hML_o60 hRL_o60
  rw [show 17 + 79 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o60_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o60_1]
  exact hPK_o60_2

-- Row win23.o61: S=45, D=62, w=17, t=17, u=8, g=12, A=103
private def cML_o61 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 62, 69, 75, 80, 84, 87, 89]
private def rIL_o61 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75]
private theorem hMF_o61 : cFastB 17 17 8 79 17 17 = 90 := by decide +kernel
private theorem hsB_o61 : Nat.sqrt 90 = 9 := by decide +kernel
private theorem hML_o61 : buildCMid 17 17 8 79 (nmin (62 + 1) 17) 0 = cML_o61 := by decide +kernel
private theorem hRL_o61 : buildRInf 12 90 200 1 = rIL_o61 := by decide +kernel
private theorem hTS_o61 : triStatsFast 62 17 17 8 = (4905, 172230, 53430) := by decide +kernel
private theorem hTR_o61_0 : triRankChunk 45 17 17 8 63 0 0 = 65610 := by decide +kernel
private theorem hTR_o61 : triRankFastB 45 62 17 17 8 = 65610 := by
  apply triRankFastB_of_chunk
  exact hTR_o61_0
private theorem hPK_o61_0 : pluckerChunk 62 17 17 8 79 12 9 cML_o61 rIL_o61 90 40 56 0 0 = (82146, 1767391) := by decide +kernel
private theorem hPK_o61_1 : pluckerChunk 62 17 17 8 79 12 9 cML_o61 rIL_o61 90 40 16 82146 1767391 = (95871, 2366762) := by decide +kernel
private theorem hPK_o61_2 : pluckerChunk 62 17 17 8 79 12 9 cML_o61 rIL_o61 90 16 0 95871 2366762 = (95871, 2366762) := by decide +kernel
private theorem hPK_o61 : pluckerUGFast 62 17 17 8 79 12 = (95871, 2366762) := by
  apply pluckerUGFast_of_chunk hMF_o61 hsB_o61 hML_o61 hRL_o61
  rw [show 17 + 79 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o61_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o61_1]
  exact hPK_o61_2

private theorem oneBudget30 (h : ℕ) (hl : 3550 ≤ h) (hu : h ≤ 3569) :
    asymSurplus ⟨45, 62, 17, 17, 8, 12, 103⟩ 1 h := by
  have ht := (triStatsFast_eq 62 17 17 8).symm.trans hTS_o60
  have hr := (triRankFastB_eq 45 62 17 17 8).symm.trans hTR_o60
  have hp := (pluckerUGFast_eq 62 17 17 8 79 1 (by decide) (by decide +kernel)).symm.trans hPK_o60
  have hq := (pluckerUGFast_eq 62 17 17 8 79 12 (by decide) (by decide +kernel)).symm.trans hPK_o61
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (62 : ℕ) + 17 = 79 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega


-- Row win24.o62: S=50, D=68, w=20, t=20, u=9, g=2, A=94
private def cML_o62 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_o62 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112]
private theorem hMF_o62 : cFastB 20 20 9 88 20 20 = 120 := by decide +kernel
private theorem hsB_o62 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_o62 : buildCMid 20 20 9 88 (nmin (68 + 1) 20) 0 = cML_o62 := by decide +kernel
private theorem hRL_o62 : buildRInf 2 120 200 1 = rIL_o62 := by decide +kernel
private theorem hTS_o62 : triStatsFast 68 20 20 9 = (7080, 274910, 90505) := by decide +kernel
private theorem hTR_o62_0 : triRankChunk 50 20 20 9 69 0 0 = 105604 := by decide +kernel
private theorem hTR_o62 : triRankFastB 50 68 20 20 9 = 105604 := by
  apply triRankFastB_of_chunk
  exact hTR_o62_0
private theorem hPK_o62_0 : pluckerChunk 68 20 20 9 88 2 10 cML_o62 rIL_o62 120 40 68 0 0 = (158930, 1548809) := by decide +kernel
private theorem hPK_o62_1 : pluckerChunk 68 20 20 9 88 2 10 cML_o62 rIL_o62 120 40 28 158930 1548809 = (242176, 4433419) := by decide +kernel
private theorem hPK_o62_2 : pluckerChunk 68 20 20 9 88 2 10 cML_o62 rIL_o62 120 28 0 242176 4433419 = (242267, 4439270) := by decide +kernel
private theorem hPK_o62 : pluckerUGFast 68 20 20 9 88 2 = (242267, 4439270) := by
  apply pluckerUGFast_of_chunk hMF_o62 hsB_o62 hML_o62 hRL_o62
  rw [show 20 + 88 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o62_0]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o62_1]
  exact hPK_o62_2

-- Row win24.o63: S=50, D=68, w=20, t=20, u=9, g=13, A=94
private def cML_o63 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_o63 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem hMF_o63 : cFastB 20 20 9 88 20 20 = 120 := by decide +kernel
private theorem hsB_o63 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_o63 : buildCMid 20 20 9 88 (nmin (68 + 1) 20) 0 = cML_o63 := by decide +kernel
private theorem hRL_o63 : buildRInf 13 120 200 1 = rIL_o63 := by decide +kernel
private theorem hTS_o63 : triStatsFast 68 20 20 9 = (7080, 274910, 90505) := by decide +kernel
private theorem hTR_o63_0 : triRankChunk 50 20 20 9 69 0 0 = 105604 := by decide +kernel
private theorem hTR_o63 : triRankFastB 50 68 20 20 9 = 105604 := by
  apply triRankFastB_of_chunk
  exact hTR_o63_0
private theorem hPK_o63_0 : pluckerChunk 68 20 20 9 88 13 10 cML_o63 rIL_o63 120 40 68 0 0 = (118685, 2575291) := by decide +kernel
private theorem hPK_o63_1 : pluckerChunk 68 20 20 9 88 13 10 cML_o63 rIL_o63 120 40 28 118685 2575291 = (152138, 4049993) := by decide +kernel
private theorem hPK_o63_2 : pluckerChunk 68 20 20 9 88 13 10 cML_o63 rIL_o63 120 28 0 152138 4049993 = (152138, 4049993) := by decide +kernel
private theorem hPK_o63 : pluckerUGFast 68 20 20 9 88 13 = (152138, 4049993) := by
  apply pluckerUGFast_of_chunk hMF_o63 hsB_o63 hML_o63 hRL_o63
  rw [show 20 + 88 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o63_0]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o63_1]
  exact hPK_o63_2

private theorem oneBudget31 (h : ℕ) (hl : 3570 ≤ h) (hu : h ≤ 3600) :
    asymSurplus ⟨50, 68, 20, 20, 9, 13, 94⟩ 2 h := by
  have ht := (triStatsFast_eq 68 20 20 9).symm.trans hTS_o62
  have hr := (triRankFastB_eq 50 68 20 20 9).symm.trans hTR_o62
  have hp := (pluckerUGFast_eq 68 20 20 9 88 2 (by decide) (by decide +kernel)).symm.trans hPK_o62
  have hq := (pluckerUGFast_eq 68 20 20 9 88 13 (by decide) (by decide +kernel)).symm.trans hPK_o63
  simp only [Prod.mk.injEq] at ht hp hq
  have hcard : Fintype.card I = n7000 := ProximityPrize.Benchmark.IRSProfile.card_index
  unfold asymSurplus
  dsimp only
  rw [ht.1, ht.2.1, ht.2.2, hcard, hr, show (68 : ℕ) + 20 = 88 by decide, hp.1, hp.2, hq.1, hq.2]
  norm_num [b7000, T7000, n7000]
  omega

theorem budgetE22 (i : Fin 25) {h : ℕ} (hlo : (win i).lo ≤ h) (hhi : h ≤ (win i).hi) :
    0 < h ∧ asymSurplus (eRow22 (win i).hi) (eOrder22 (win i).hi) h := by
  have hmin : ∀ j, 1058 ≤ (win j).lo := by intro j; fin_cases j <;> decide
  have h1 := (hmin i).trans hlo
  refine ⟨by omega, ?_⟩
  fin_cases i
  · exact oneBudget7 h ((by decide : 1058 ≤ (win 0).lo).trans hlo) (hhi.trans (by decide))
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
