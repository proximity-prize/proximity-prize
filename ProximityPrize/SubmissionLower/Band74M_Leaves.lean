import ProximityPrize.SubmissionLower.Band74M_BankRealAxis

namespace Band74M

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6974.Band74M.Leaves
open _root_.Research6969.PhysicalWindow (Cover)
open Koala6974.Band74M.RectPower (Positive entry391k)
open Koala6974.Band74M.RectPower (entryOfBank)

private theorem lbank_ok (m b j u N P : ℕ)
    (jm : 2 * j ≤ m) (mb : m + j ≤ b + 1) (jb : 2 * j ≤ b) (small : b < K1.p)
    (rows : 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j = 6 * N)
    (pole : Nat.ble (Nat.add (PoleAffine6970.chargePrefix (b + 1) (j + 1) (b - j + 1))
      (ZPoleFast.tailSumF b j (Nat.mul 2 j))) P = true) :
    P3_7_1.BankOK ⟨⟨m, b, j, u⟩, N, P⟩ := by
  have actual := P1_7_1_2.six_nodeRows ⟨m, b, j, u⟩ jm mb
  change 6 * P1_7_1.nodeRows ⟨m, b, j, u⟩ = 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows ⟨m, b, j, u⟩ = N; omega, ZPoleFast.certified_of_fast b j P jb pole, small⟩

abbrev lbank_2501_3481_756_340000 : P1_7.Bank := ⟨⟨2501,3481,756,340000⟩,471105883865088,4042257546450⟩
theorem lbank_2501_3481_756_340000_ok : P3_7_1.BankOK lbank_2501_3481_756_340000 :=
  lbank_ok 2501 3481 756 340000 471105883865088 4042257546450 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev lbank_2739_3813_828_340000 : P1_7.Bank := ⟨⟨2739,3813,828,340000⟩,618735167078400,5817567966359⟩
theorem lbank_2739_3813_828_340000_ok : P3_7_1.BankOK lbank_2739_3813_828_340000 :=
  lbank_ok 2739 3813 828 340000 618735167078400 5817567966359 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev lbank_2746_3813_828_340000 : P1_7.Bank := ⟨⟨2746,3813,828,340000⟩,622278092259328,5817567966359⟩
theorem lbank_2746_3813_828_340000_ok : P3_7_1.BankOK lbank_2746_3813_828_340000 :=
  lbank_ok 2746 3813 828 340000 622278092259328 5817567966359 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cover_cons {P : ℕ → ℕ → Prop} {last first e : ℕ} {rest : List ℕ}
    (h1 : first ≤ e) (h2 : e ≤ last) (hp : P first e)
    (ht : Cover P last (e + 1) rest) : Cover P last first (e :: rest) :=
  ⟨h1, h2, hp, ht⟩

theorem lf_29_13_1 : Cover (Positive (entryOfBank lbank_2739_3813_828_340000 29 1 12 169 128780 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_29_13_2 : Cover (Positive (entry391k 29 2 11 219 257561 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_29_13_3 : Cover (Positive (entry391k 29 3 10 285 386342 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_29_13_4 : Cover (Positive (entry391k 29 4 9 415 515123 292000 48000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_29_13_5 : Cover (Positive (entry391k 29 5 8 611 643904 292000 48000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_29_13_6 : Cover (Positive (entry391k 29 6 7 1067 772685 265000 75000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_29_13_7 : Cover (Positive (entry391k 29 7 6 2495 901466 230000 110000)) 2290 2277 [2278, 2290] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_30_13_1 : Cover (Positive (entryOfBank lbank_2739_3813_828_340000 30 1 12 145 128780 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_30_13_2 : Cover (Positive (entry391k 30 2 11 189 257561 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_30_13_3 : Cover (Positive (entry391k 30 3 10 229 386342 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_30_13_4 : Cover (Positive (entryOfBank lbank_2739_3813_828_340000 30 4 9 307 515123 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_30_13_5 : Cover (Positive (entry391k 30 5 8 421 643904 292000 48000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_30_13_6 : Cover (Positive (entry391k 30 6 7 637 772685 292000 48000)) 2290 2277 [2288, 2290] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_30_13_7 : Cover (Positive (entry391k 30 7 6 1067 901466 265000 75000)) 2290 2277 [2278, 2290] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_31_13_1 : Cover (Positive (entry391k 31 1 12 129 128780 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_31_13_2 : Cover (Positive (entryOfBank lbank_2501_3481_756_340000 31 2 11 159 257561 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_31_13_3 : Cover (Positive (entry391k 31 3 10 193 386342 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_31_13_4 : Cover (Positive (entry391k 31 4 9 239 515123 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_31_13_5 : Cover (Positive (entry391k 31 5 8 325 643904 292000 48000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_31_13_6 : Cover (Positive (entry391k 31 6 7 425 772685 292000 48000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_31_13_7 : Cover (Positive (entry391k 31 7 6 649 901466 265000 75000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_32_13_1 : Cover (Positive (entry391k 32 1 12 115 128780 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_32_13_2 : Cover (Positive (entryOfBank lbank_2739_3813_828_340000 32 2 11 139 257561 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_32_13_3 : Cover (Positive (entry391k 32 3 10 169 386342 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_32_13_4 : Cover (Positive (entry391k 32 4 9 199 515123 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_32_13_5 : Cover (Positive (entry391k 32 5 8 251 643904 312000 28000)) 2290 2277 [2280, 2290] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_32_13_6 : Cover (Positive (entry391k 32 6 7 321 772685 292000 48000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_13_1 : Cover (Positive (entry391k 33 1 12 105 128780 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_13_2 : Cover (Positive (entry391k 33 2 11 125 257561 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_13_3 : Cover (Positive (entryOfBank lbank_2501_3481_756_340000 33 3 10 149 386342 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_13_4 : Cover (Positive (entry391k 33 4 9 171 515123 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_13_5 : Cover (Positive (entry391k 33 5 8 203 643904 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_13_6 : Cover (Positive (entry391k 33 6 7 259 772685 292000 48000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_14_1 : Cover (Positive (entry391k 34 1 13 105 128780 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_14_2 : Cover (Positive (entryOfBank lbank_2739_3813_828_340000 34 2 12 123 257561 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_14_3 : Cover (Positive (entry391k 34 3 11 149 386342 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_14_4 : Cover (Positive (entry391k 34 4 10 169 515123 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_14_5 : Cover (Positive (entry391k 34 5 9 201 643904 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_14_6 : Cover (Positive (entry391k 34 6 8 253 772685 292000 48000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_14_1 : Cover (Positive (entry391k 35 1 13 97 128780 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_14_2 : Cover (Positive (entryOfBank lbank_2739_3813_828_340000 35 2 12 111 257561 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_14_3 : Cover (Positive (entryOfBank lbank_2501_3481_756_340000 35 3 11 131 386342 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_14_4 : Cover (Positive (entry391k 35 4 10 149 515123 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_14_5 : Cover (Positive (entry391k 35 5 9 169 643904 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_14_6 : Cover (Positive (entryOfBank lbank_2739_3813_828_340000 35 6 8 205 772685 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_14_1 : Cover (Positive (entry391k 36 1 13 91 128780 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_14_2 : Cover (Positive (entry391k 36 2 12 103 257561 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_14_3 : Cover (Positive (entryOfBank lbank_2501_3481_756_340000 36 3 11 117 386342 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_14_4 : Cover (Positive (entry391k 36 4 10 135 515123 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_14_5 : Cover (Positive (entry391k 36 5 9 149 643904 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_14_6 : Cover (Positive (entry391k 36 6 8 171 772685 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_14_1 : Cover (Positive (entry391k 37 1 13 87 128780 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_14_2 : Cover (Positive (entry391k 37 2 12 95 257561 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_14_3 : Cover (Positive (entryOfBank lbank_2739_3813_828_340000 37 3 11 107 386342 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_14_4 : Cover (Positive (entry391k 37 4 10 123 515123 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_14_5 : Cover (Positive (entry391k 37 5 9 131 643904 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_14_1 : Cover (Positive (entry391k 38 1 13 83 128780 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_14_2 : Cover (Positive (entry391k 38 2 12 89 257561 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_14_3 : Cover (Positive (entryOfBank lbank_2739_3813_828_340000 38 3 11 99 386342 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_14_4 : Cover (Positive (entryOfBank lbank_2501_3481_756_340000 38 4 10 111 515123 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_14_5 : Cover (Positive (entry391k 38 5 9 119 643904 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_14_1 : Cover (Positive (entry391k 39 1 13 79 128780 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_14_2 : Cover (Positive (entry391k 39 2 12 85 257561 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_14_3 : Cover (Positive (entry391k 39 3 11 93 386342 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_14_4 : Cover (Positive (entryOfBank lbank_2739_3813_828_340000 39 4 10 103 515123 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_14_5 : Cover (Positive (entry391k 39 5 9 109 643904 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_14_1 : Cover (Positive (entry391k 40 1 13 77 128780 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_14_2 : Cover (Positive (entry391k 40 2 12 81 257561 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_14_3 : Cover (Positive (entry391k 40 3 11 87 386342 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_14_4 : Cover (Positive (entryOfBank lbank_2739_3813_828_340000 40 4 10 95 515123 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_14_5 : Cover (Positive (entry391k 40 5 9 101 643904 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_14_1 : Cover (Positive (entry391k 41 1 13 73 128780 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_14_2 : Cover (Positive (entry391k 41 2 12 77 257561 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_14_3 : Cover (Positive (entry391k 41 3 11 83 386342 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_14_4 : Cover (Positive (entry391k 41 4 10 89 515123 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_14_5 : Cover (Positive (entry391k 41 5 9 93 643904 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_15_1 : Cover (Positive (entry391k 42 1 14 73 128780 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_15_2 : Cover (Positive (entry391k 42 2 13 77 257561 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_15_3 : Cover (Positive (entry391k 42 3 12 81 386342 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_15_4 : Cover (Positive (entryOfBank lbank_2746_3813_828_340000 42 4 11 87 515123 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_15_5 : Cover (Positive (entry391k 42 5 10 93 643904 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_15_1 : Cover (Positive (entry391k 43 1 14 71 128780 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_15_2 : Cover (Positive (entry391k 43 2 13 73 257561 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_15_3 : Cover (Positive (entry391k 43 3 12 77 386342 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_15_4 : Cover (Positive (entry391k 43 4 11 83 515123 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_15_5 : Cover (Positive (entry391k 43 5 10 85 643904 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_15_1 : Cover (Positive (entry391k 44 1 14 69 128780 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_15_2 : Cover (Positive (entry391k 44 2 13 71 257561 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_15_3 : Cover (Positive (entry391k 44 3 12 75 386342 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_15_4 : Cover (Positive (entry391k 44 4 11 79 515123 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_15_5 : Cover (Positive (entry391k 44 5 10 81 643904 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_15_1 : Cover (Positive (entry391k 46 1 14 65 128780 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_15_2 : Cover (Positive (entry391k 46 2 13 67 257561 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_15_3 : Cover (Positive (entry391k 46 3 12 69 386342 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_15_4 : Cover (Positive (entry391k 46 4 11 71 515123 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_15_5 : Cover (Positive (entry391k 46 5 10 71 643904 312000 28000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_48_15_1 : Cover (Positive (entryOfBank lbank_2501_3481_756_340000 48 1 14 61 128780 332000 8000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_48_15_2 : Cover (Positive (entry391k 48 2 13 63 257561 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_48_15_3 : Cover (Positive (entry391k 48 3 12 63 386342 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_48_15_4 : Cover (Positive (entry391k 48 4 11 65 515123 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_50_16_1 : Cover (Positive (entryOfBank lbank_2501_3481_756_340000 50 1 15 59 128780 332000 8000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_50_16_2 : Cover (Positive (entry391k 50 2 14 61 257561 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_50_16_3 : Cover (Positive (entry391k 50 3 13 61 386342 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_50_16_4 : Cover (Positive (entry391k 50 4 12 63 515123 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_52_16_1 : Cover (Positive (entryOfBank lbank_2501_3481_756_340000 52 1 15 57 128780 332000 8000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_52_16_2 : Cover (Positive (entry391k 52 2 14 59 257561 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_52_16_3 : Cover (Positive (entry391k 52 3 13 59 386342 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_52_16_4 : Cover (Positive (entry391k 52 4 12 59 515123 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_55_17_1 : Cover (Positive (entryOfBank lbank_2739_3813_828_340000 55 1 16 55 128780 332000 8000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_55_17_2 : Cover (Positive (entry391k 55 2 15 57 257561 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_55_17_3 : Cover (Positive (entry391k 55 3 14 55 386342 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_55_17_4 : Cover (Positive (entry391k 55 4 13 55 515123 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_58_17_1 : Cover (Positive (entryOfBank lbank_2501_3481_756_340000 58 1 16 51 128780 332000 8000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_58_17_2 : Cover (Positive (entryOfBank lbank_2501_3481_756_340000 58 2 15 53 257561 332000 8000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_58_17_3 : Cover (Positive (entry391k 58 3 14 53 386342 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_58_17_4 : Cover (Positive (entry391k 58 4 13 51 515123 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_60_18_1 : Cover (Positive (entryOfBank lbank_2739_3813_828_340000 60 1 17 51 128780 332000 8000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_60_18_2 : Cover (Positive (entry391k 60 2 16 53 257561 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_60_18_3 : Cover (Positive (entry391k 60 3 15 51 386342 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_60_18_4 : Cover (Positive (entry391k 60 4 14 49 515123 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_62_18_1 : Cover (Positive (entryOfBank lbank_2501_3481_756_340000 62 1 17 49 128780 332000 8000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_62_18_2 : Cover (Positive (entry391k 62 2 16 51 257561 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_62_18_3 : Cover (Positive (entry391k 62 3 15 49 386342 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_62_18_4 : Cover (Positive (entry391k 62 4 14 47 515123 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_65_18_1 : Cover (Positive (entryOfBank lbank_2501_3481_756_340000 65 1 17 47 128780 332000 8000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_65_18_2 : Cover (Positive (entryOfBank lbank_2739_3813_828_340000 65 2 16 49 257561 332000 8000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_65_18_3 : Cover (Positive (entry391k 65 3 15 47 386342 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_65_18_4 : Cover (Positive (entry391k 65 4 14 45 515123 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_70_19_1 : Cover (Positive (entryOfBank lbank_2501_3481_756_340000 70 1 18 45 128780 332000 8000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_70_19_2 : Cover (Positive (entryOfBank lbank_2739_3813_828_340000 70 2 17 47 257561 332000 8000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_70_19_3 : Cover (Positive (entry391k 70 3 16 45 386342 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_70_19_4 : Cover (Positive (entry391k 70 4 15 43 515123 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_75_20_1 : Cover (Positive (entry391k 75 1 19 45 128780 332000 8000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_75_20_2 : Cover (Positive (entryOfBank lbank_2739_3813_828_340000 75 2 18 45 257561 332000 8000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_75_20_3 : Cover (Positive (entry391k 75 3 17 43 386342 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_75_20_4 : Cover (Positive (entry391k 75 4 16 39 515123 325000 15000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_80_21_1 : Cover (Positive (entry391k 80 1 20 43 128780 332000 8000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_80_21_2 : Cover (Positive (entryOfBank lbank_2739_3813_828_340000 80 2 19 43 257561 332000 8000)) 2290 2277 [2290] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_80_21_3 : Cover (Positive (entry391k 80 3 18 41 386342 325000 15000)) 2290 2277 [2288, 2290] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_80_21_4 : Cover (Positive (entry391k 80 4 17 29 515123 230000 110000)) 2290 2277 [2289, 2290] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)

end Koala6974.Band74M.Leaves
end Band74M
