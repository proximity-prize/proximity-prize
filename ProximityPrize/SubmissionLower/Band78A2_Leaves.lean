import ProximityPrize.SubmissionLower.Band78_OrdCoreS2
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Band78A2.Leaves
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

abbrev lbank_2263_3150_684_228000 : P1_7.Bank := ⟨⟨2263, 3150, 684, 228000⟩, 349051986903040, 2710841192035⟩
theorem lbank_2263_3150_684_228000_ok : P3_7_1.BankOK lbank_2263_3150_684_228000 :=
  lbank_ok 2263 3150 684 228000 349051986903040 2710841192035 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev lbank_2268_3150_684_228000 : P1_7.Bank := ⟨⟨2268, 3150, 684, 228000⟩, 350779437219840, 2710841192035⟩
theorem lbank_2268_3150_684_228000_ok : P3_7_1.BankOK lbank_2268_3150_684_228000 :=
  lbank_ok 2268 3150 684 228000 350779437219840 2710841192035 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev lbank_2501_3481_756_228000 : P1_7.Bank := ⟨⟨2501, 3481, 756, 228000⟩, 471105883865088, 4042257546450⟩
theorem lbank_2501_3481_756_228000_ok : P3_7_1.BankOK lbank_2501_3481_756_228000 :=
  lbank_ok 2501 3481 756 228000 471105883865088 4042257546450 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev lbank_2507_3481_756_228000 : P1_7.Bank := ⟨⟨2507, 3481, 756, 228000⟩, 473637818204160, 4042257546450⟩
theorem lbank_2507_3481_756_228000_ok : P3_7_1.BankOK lbank_2507_3481_756_228000 :=
  lbank_ok 2507 3481 756 228000 473637818204160 4042257546450 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev lbank_2739_3813_828_228000 : P1_7.Bank := ⟨⟨2739, 3813, 828, 228000⟩, 618735167078400, 5817567966359⟩
theorem lbank_2739_3813_828_228000_ok : P3_7_1.BankOK lbank_2739_3813_828_228000 :=
  lbank_ok 2739 3813 828 228000 618735167078400 5817567966359 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev lbank_2746_3813_828_228000 : P1_7.Bank := ⟨⟨2746, 3813, 828, 228000⟩, 622278092259328, 5817567966359⟩
theorem lbank_2746_3813_828_228000_ok : P3_7_1.BankOK lbank_2746_3813_828_228000 :=
  lbank_ok 2746 3813 828 228000 622278092259328 5817567966359 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev lbank_2978_4145_900_228000 : P1_7.Bank := ⟨⟨2978, 4145, 900, 228000⟩, 794969684312064, 8121946626507⟩
theorem lbank_2978_4145_900_228000_ok : P3_7_1.BankOK lbank_2978_4145_900_228000 :=
  lbank_ok 2978 4145 900 228000 794969684312064 8121946626507 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem lf_33_15_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 33 1 14 145 128739 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_15_2 : Cover (Positive (entryOfBank lbank_2263_3150_684_228000 33 2 13 183 257479 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_15_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 33 3 12 227 386219 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_15_4 : Cover (Positive (entryOfBank lbank_2739_3813_828_228000 33 4 11 299 514959 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_15_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 33 5 10 419 643699 180000 48000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_15_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 33 6 9 621 772439 180000 48000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_15_7 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 33 7 8 1087 901179 153000 75000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_15_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 34 1 14 129 128739 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_15_2 : Cover (Positive (entryOfBank lbank_2501_3481_756_228000 34 2 13 159 257479 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_15_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 34 3 12 195 386219 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_15_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 34 4 11 241 514959 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_15_5 : Cover (Positive (entryOfBank lbank_2501_3481_756_228000 34 5 10 323 643699 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_15_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 34 6 9 435 772439 180000 48000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_15_7 : Cover (Positive (entryOfBank lbank_2746_3813_828_228000 34 7 8 663 901179 180000 48000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_15_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 35 1 14 117 128739 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_15_2 : Cover (Positive (entryOfBank lbank_2739_3813_828_228000 35 2 13 141 257479 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_15_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 35 3 12 173 386219 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_15_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 35 4 11 203 514959 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_15_5 : Cover (Positive (entryOfBank lbank_2739_3813_828_228000 35 5 10 257 643699 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_15_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 35 6 9 337 772439 180000 48000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_15_7 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 35 7 8 453 901179 180000 48000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_15_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 36 1 14 109 128739 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_15_2 : Cover (Positive (entryOfBank lbank_2739_3813_828_228000 36 2 13 127 257479 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_15_3 : Cover (Positive (entryOfBank lbank_2501_3481_756_228000 36 3 12 153 386219 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_15_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 36 4 11 177 514959 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_15_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 36 5 10 213 643699 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_15_6 : Cover (Positive (entryOfBank lbank_2501_3481_756_228000 36 6 9 271 772439 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_15_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 37 1 14 101 128739 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_15_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 37 2 13 117 257479 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_15_3 : Cover (Positive (entryOfBank lbank_2501_3481_756_228000 37 3 12 137 386219 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_15_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 37 4 11 159 514959 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_15_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 37 5 10 183 643699 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_15_6 : Cover (Positive (entryOfBank lbank_2739_3813_828_228000 37 6 9 221 772439 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_16_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 38 1 15 101 128739 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_16_2 : Cover (Positive (entryOfBank lbank_2739_3813_828_228000 38 2 14 115 257479 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_16_3 : Cover (Positive (entryOfBank lbank_2501_3481_756_228000 38 3 13 135 386219 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_16_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 38 4 12 157 514959 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_16_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 38 5 11 181 643699 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_16_6 : Cover (Positive (entryOfBank lbank_2739_3813_828_228000 38 6 10 219 772439 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_16_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 39 1 15 95 128739 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_16_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 39 2 14 107 257479 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_16_3 : Cover (Positive (entryOfBank lbank_2739_3813_828_228000 39 3 13 123 386219 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_16_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 39 4 12 143 514959 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_16_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 39 5 11 159 643699 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_16_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 39 6 10 185 772439 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_16_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 40 1 15 91 128739 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_16_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 40 2 14 101 257479 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_16_3 : Cover (Positive (entryOfBank lbank_2739_3813_828_228000 40 3 13 113 386219 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_16_4 : Cover (Positive (entryOfBank lbank_2263_3150_684_228000 40 4 12 129 514959 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_16_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 40 5 11 143 643699 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_16_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 40 6 10 161 772439 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_16_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 41 1 15 87 128739 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_16_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 41 2 14 95 257479 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_16_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 41 3 13 105 386219 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_16_4 : Cover (Positive (entryOfBank lbank_2501_3481_756_228000 41 4 12 119 514959 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_16_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 41 5 11 129 643699 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_16_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 41 6 10 141 772439 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_16_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 42 1 15 83 128739 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_16_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 42 2 14 89 257479 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_16_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 42 3 13 99 386219 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_16_4 : Cover (Positive (entryOfBank lbank_2501_3481_756_228000 42 4 12 109 514959 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_16_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 42 5 11 119 643699 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_16_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 42 6 10 127 772439 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_16_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 43 1 15 79 128739 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_16_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 43 2 14 85 257479 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_16_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 43 3 13 93 386219 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_16_4 : Cover (Positive (entryOfBank lbank_2739_3813_828_228000 43 4 12 101 514959 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_16_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 43 5 11 109 643699 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_17_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 44 1 16 79 128739 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_17_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 44 2 15 85 257479 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_17_3 : Cover (Positive (entryOfBank lbank_2746_3813_828_228000 44 3 14 91 386219 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_17_4 : Cover (Positive (entryOfBank lbank_2739_3813_828_228000 44 4 13 101 514959 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_17_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 44 5 12 109 643699 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_17_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 46 1 16 75 128739 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_17_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 46 2 15 79 257479 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_17_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 46 3 14 83 386219 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_17_4 : Cover (Positive (entryOfBank lbank_2739_3813_828_228000 46 4 13 89 514959 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_17_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 46 5 12 95 643699 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_48_17_1 : Cover (Positive (entryOfBank lbank_2268_3150_684_228000 48 1 16 69 128739 220000 8000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_48_17_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 48 2 15 73 257479 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_48_17_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 48 3 14 77 386219 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_48_17_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 48 4 13 81 514959 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_48_17_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 48 5 12 85 643699 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_50_18_1 : Cover (Positive (entryOfBank lbank_2263_3150_684_228000 50 1 17 67 128739 220000 8000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_50_18_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 50 2 16 71 257479 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_50_18_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 50 3 15 73 386219 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_50_18_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 50 4 14 77 514959 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_50_18_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 50 5 13 79 643699 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_52_18_1 : Cover (Positive (entryOfBank lbank_2501_3481_756_228000 52 1 17 65 128739 220000 8000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_52_18_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 52 2 16 67 257479 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_52_18_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 52 3 15 69 386219 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_52_18_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 52 4 14 71 514959 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_52_18_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 52 5 13 73 643699 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_54_18_1 : Cover (Positive (entryOfBank lbank_2507_3481_756_228000 54 1 17 61 128739 220000 8000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_54_18_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 54 2 16 65 257479 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_54_18_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 54 3 15 65 386219 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_54_18_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 54 4 14 65 514959 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_54_18_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 54 5 13 65 643699 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_56_19_1 : Cover (Positive (entryOfBank lbank_2501_3481_756_228000 56 1 18 61 128739 220000 8000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_56_19_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 56 2 17 63 257479 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_56_19_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 56 3 16 63 386219 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_56_19_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 56 4 15 63 514959 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_56_19_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 56 5 14 63 643699 200000 28000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_58_19_1 : Cover (Positive (entryOfBank lbank_2263_3150_684_228000 58 1 18 57 128739 220000 8000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_58_19_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 58 2 17 61 257479 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_58_19_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 58 3 16 61 386219 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_58_19_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 58 4 15 61 514959 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_58_19_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 58 5 14 55 643699 180000 48000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_60_20_1 : Cover (Positive (entryOfBank lbank_2501_3481_756_228000 60 1 19 57 128739 220000 8000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_60_20_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 60 2 18 59 257479 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_60_20_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 60 3 17 59 386219 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_60_20_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 60 4 16 59 514959 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_60_20_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 60 5 15 51 643699 180000 48000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_62_20_1 : Cover (Positive (entryOfBank lbank_2501_3481_756_228000 62 1 19 55 128739 220000 8000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_62_20_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 62 2 18 57 257479 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_62_20_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 62 3 17 57 386219 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_62_20_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 62 4 16 55 514959 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_64_20_1 : Cover (Positive (entryOfBank lbank_2501_3481_756_228000 64 1 19 53 128739 220000 8000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_64_20_2 : Cover (Positive (entryOfBank lbank_2501_3481_756_228000 64 2 18 55 257479 220000 8000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_64_20_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 64 3 17 55 386219 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_64_20_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_228000 64 4 16 53 514959 213000 15000)) 2331 2329 [2331] := ⟨by decide, by decide, by decide +kernel, rfl⟩

end Koala6978.Band78A2.Leaves
