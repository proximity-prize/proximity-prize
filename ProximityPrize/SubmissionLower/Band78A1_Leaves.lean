import ProximityPrize.SubmissionLower.Band78_OrdCoreS2
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Band78A1.Leaves
open _root_.Research6969.PhysicalWindow (Cover)
open Koala6978.Band2429.RectPower (Positive)
open Koala6978.Band78.RectPowerS2 (entryOfBank)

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

abbrev lbank_2263_3150_684_231000 : P1_7.Bank := ⟨⟨2263, 3150, 684, 231000⟩, 349051986903040, 2710841192035⟩
theorem lbank_2263_3150_684_231000_ok : P3_7_1.BankOK lbank_2263_3150_684_231000 :=
  lbank_ok 2263 3150 684 231000 349051986903040 2710841192035 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev lbank_2268_3150_684_231000 : P1_7.Bank := ⟨⟨2268, 3150, 684, 231000⟩, 350779437219840, 2710841192035⟩
theorem lbank_2268_3150_684_231000_ok : P3_7_1.BankOK lbank_2268_3150_684_231000 :=
  lbank_ok 2268 3150 684 231000 350779437219840 2710841192035 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev lbank_2501_3481_756_231000 : P1_7.Bank := ⟨⟨2501, 3481, 756, 231000⟩, 471105883865088, 4042257546450⟩
theorem lbank_2501_3481_756_231000_ok : P3_7_1.BankOK lbank_2501_3481_756_231000 :=
  lbank_ok 2501 3481 756 231000 471105883865088 4042257546450 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev lbank_2739_3813_828_231000 : P1_7.Bank := ⟨⟨2739, 3813, 828, 231000⟩, 618735167078400, 5817567966359⟩
theorem lbank_2739_3813_828_231000_ok : P3_7_1.BankOK lbank_2739_3813_828_231000 :=
  lbank_ok 2739 3813 828 231000 618735167078400 5817567966359 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev lbank_2746_3813_828_231000 : P1_7.Bank := ⟨⟨2746, 3813, 828, 231000⟩, 622278092259328, 5817567966359⟩
theorem lbank_2746_3813_828_231000_ok : P3_7_1.BankOK lbank_2746_3813_828_231000 :=
  lbank_ok 2746 3813 828 231000 622278092259328 5817567966359 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev lbank_2978_4145_900_231000 : P1_7.Bank := ⟨⟨2978, 4145, 900, 231000⟩, 794969684312064, 8121946626507⟩
theorem lbank_2978_4145_900_231000_ok : P3_7_1.BankOK lbank_2978_4145_900_231000 :=
  lbank_ok 2978 4145 900 231000 794969684312064 8121946626507 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cover_cons {P : ℕ → ℕ → Prop} {last first e : ℕ} {rest : List ℕ}
    (h1 : first ≤ e) (h2 : e ≤ last) (hp : P first e)
    (ht : Cover P last (e + 1) rest) : Cover P last first (e :: rest) :=
  ⟨h1, h2, hp, ht⟩

theorem lf_33_15_1 : Cover (Positive (entryOfBank lbank_2739_3813_828_231000 33 1 14 147 128742 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_15_2 : Cover (Positive (entryOfBank lbank_2263_3150_684_231000 33 2 13 187 257485 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_15_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 33 3 12 233 386228 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_15_4 : Cover (Positive (entryOfBank lbank_2739_3813_828_231000 33 4 11 311 514971 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_15_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 33 5 10 437 643714 183000 48000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_15_6 : Cover (Positive (entryOfBank lbank_2739_3813_828_231000 33 6 9 659 772457 183000 48000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_15_7 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 33 7 8 1177 901200 156000 75000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_15_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 34 1 14 131 128742 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_15_2 : Cover (Positive (entryOfBank lbank_2501_3481_756_231000 34 2 13 163 257485 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_15_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 34 3 12 199 386228 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_15_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 34 4 11 249 514971 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_15_5 : Cover (Positive (entryOfBank lbank_2501_3481_756_231000 34 5 10 337 643714 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_15_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 34 6 9 457 772457 183000 48000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_15_7 : Cover (Positive (entryOfBank lbank_2746_3813_828_231000 34 7 8 711 901200 183000 48000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_15_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 35 1 14 119 128742 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_15_2 : Cover (Positive (entryOfBank lbank_2501_3481_756_231000 35 2 13 143 257485 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_15_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 35 3 12 177 386228 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_15_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 35 4 11 209 514971 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_15_5 : Cover (Positive (entryOfBank lbank_2739_3813_828_231000 35 5 10 265 643714 203000 28000)) 2328 2325 [2327, 2328] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_35_15_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 35 6 9 351 772457 183000 48000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_15_7 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 35 7 8 477 901200 183000 48000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_15_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 36 1 14 111 128742 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_15_2 : Cover (Positive (entryOfBank lbank_2739_3813_828_231000 36 2 13 129 257485 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_15_3 : Cover (Positive (entryOfBank lbank_2268_3150_684_231000 36 3 12 155 386228 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_15_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 36 4 11 181 514971 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_15_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 36 5 10 219 643714 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_15_6 : Cover (Positive (entryOfBank lbank_2501_3481_756_231000 36 6 9 281 772457 203000 28000)) 2328 2325 [2325, 2328] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_37_16_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 37 1 15 109 128742 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_16_2 : Cover (Positive (entryOfBank lbank_2739_3813_828_231000 37 2 14 129 257485 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_16_3 : Cover (Positive (entryOfBank lbank_2501_3481_756_231000 37 3 13 155 386228 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_16_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 37 4 12 179 514971 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_16_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 37 5 11 217 643714 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_16_6 : Cover (Positive (entryOfBank lbank_2501_3481_756_231000 37 6 10 277 772457 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_16_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 38 1 15 103 128742 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_16_2 : Cover (Positive (entryOfBank lbank_2739_3813_828_231000 38 2 14 117 257485 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_16_3 : Cover (Positive (entryOfBank lbank_2501_3481_756_231000 38 3 13 139 386228 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_16_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 38 4 12 161 514971 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_16_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 38 5 11 185 643714 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_16_6 : Cover (Positive (entryOfBank lbank_2739_3813_828_231000 38 6 10 227 772457 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_16_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 39 1 15 97 128742 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_16_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 39 2 14 109 257485 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_16_3 : Cover (Positive (entryOfBank lbank_2501_3481_756_231000 39 3 13 125 386228 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_16_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 39 4 12 145 514971 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_16_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 39 5 11 163 643714 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_16_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 39 6 10 191 772457 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_16_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 40 1 15 91 128742 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_16_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 40 2 14 101 257485 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_16_3 : Cover (Positive (entryOfBank lbank_2739_3813_828_231000 40 3 13 115 386228 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_16_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 40 4 12 133 514971 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_16_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 40 5 11 145 643714 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_16_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 40 6 10 165 772457 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_16_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 41 1 15 87 128742 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_16_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 41 2 14 95 257485 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_16_3 : Cover (Positive (entryOfBank lbank_2739_3813_828_231000 41 3 13 107 386228 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_16_4 : Cover (Positive (entryOfBank lbank_2501_3481_756_231000 41 4 12 121 514971 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_16_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 41 5 11 133 643714 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_16_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 41 6 10 145 772457 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_16_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 42 1 15 83 128742 216000 15000)) 2328 2325 [2327, 2328] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_42_16_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 42 2 14 91 257485 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_16_3 : Cover (Positive (entryOfBank lbank_2739_3813_828_231000 42 3 13 99 386228 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_16_4 : Cover (Positive (entryOfBank lbank_2501_3481_756_231000 42 4 12 111 514971 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_16_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 42 5 11 121 643714 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_16_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 42 6 10 131 772457 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_17_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 43 1 16 83 128742 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_17_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 43 2 15 91 257485 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_17_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 43 3 14 99 386228 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_17_4 : Cover (Positive (entryOfBank lbank_2746_3813_828_231000 43 4 13 111 514971 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_17_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 43 5 12 121 643714 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_17_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 43 6 11 129 772457 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_17_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 44 1 16 81 128742 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_17_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 44 2 15 85 257485 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_17_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 44 3 14 93 386228 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_17_4 : Cover (Positive (entryOfBank lbank_2739_3813_828_231000 44 4 13 103 514971 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_17_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 44 5 12 111 643714 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_17_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 46 1 16 75 128742 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_17_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 46 2 15 79 257485 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_17_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 46 3 14 85 386228 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_17_4 : Cover (Positive (entryOfBank lbank_2739_3813_828_231000 46 4 13 91 514971 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_17_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 46 5 12 97 643714 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_48_17_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 48 1 16 71 128742 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_48_17_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 48 2 15 75 257485 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_48_17_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 48 3 14 77 386228 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_48_17_4 : Cover (Positive (entryOfBank lbank_2739_3813_828_231000 48 4 13 81 514971 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_48_17_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 48 5 12 87 643714 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_50_18_1 : Cover (Positive (entryOfBank lbank_2263_3150_684_231000 50 1 17 69 128742 223000 8000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_50_18_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 50 2 16 71 257485 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_50_18_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 50 3 15 75 386228 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_50_18_4 : Cover (Positive (entryOfBank lbank_2739_3813_828_231000 50 4 14 77 514971 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_50_18_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 50 5 13 81 643714 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_52_18_1 : Cover (Positive (entryOfBank lbank_2263_3150_684_231000 52 1 17 65 128742 223000 8000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_52_18_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 52 2 16 69 257485 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_52_18_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 52 3 15 69 386228 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_52_18_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 52 4 14 71 514971 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_52_18_5 : Cover (Positive (entryOfBank lbank_2501_3481_756_231000 52 5 13 73 643714 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_54_19_1 : Cover (Positive (entryOfBank lbank_2263_3150_684_231000 54 1 18 63 128742 223000 8000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_54_19_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 54 2 17 67 257485 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_54_19_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 54 3 16 67 386228 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_54_19_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 54 4 15 69 514971 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_54_19_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 54 5 14 71 643714 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_56_19_1 : Cover (Positive (entryOfBank lbank_2501_3481_756_231000 56 1 18 61 128742 223000 8000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_56_19_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 56 2 17 63 257485 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_56_19_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 56 3 16 63 386228 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_56_19_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 56 4 15 65 514971 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_56_19_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 56 5 14 63 643714 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_58_19_1 : Cover (Positive (entryOfBank lbank_2501_3481_756_231000 58 1 18 59 128742 223000 8000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_58_19_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 58 2 17 61 257485 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_58_19_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 58 3 16 61 386228 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_58_19_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 58 4 15 61 514971 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_58_19_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 58 5 14 59 643714 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_60_20_1 : Cover (Positive (entryOfBank lbank_2501_3481_756_231000 60 1 19 57 128742 223000 8000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_60_20_2 : Cover (Positive (entryOfBank lbank_2263_3150_684_231000 60 2 18 59 257485 223000 8000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_60_20_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 60 3 17 59 386228 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_60_20_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 60 4 16 59 514971 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_60_20_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 60 5 15 55 643714 203000 28000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_62_20_1 : Cover (Positive (entryOfBank lbank_2501_3481_756_231000 62 1 19 55 128742 223000 8000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_62_20_2 : Cover (Positive (entryOfBank lbank_2263_3150_684_231000 62 2 18 57 257485 223000 8000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_62_20_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 62 3 17 57 386228 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_62_20_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 62 4 16 57 514971 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_64_21_1 : Cover (Positive (entryOfBank lbank_2739_3813_828_231000 64 1 20 55 128742 223000 8000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_64_21_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 64 2 19 57 257485 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_64_21_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 64 3 18 57 386228 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_64_21_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_231000 64 4 17 55 514971 216000 15000)) 2328 2325 [2328] := ⟨by decide, by decide, by decide +kernel, rfl⟩

end Koala6978.Band78A1.Leaves
