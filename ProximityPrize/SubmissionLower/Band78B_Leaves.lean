import ProximityPrize.SubmissionLower.Band78_OrdCoreS2
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Band78B.Leaves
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

abbrev lbank_2263_3150_684_259000 : P1_7.Bank := ⟨⟨2263, 3150, 684, 259000⟩, 349051986903040, 2710841192035⟩
theorem lbank_2263_3150_684_259000_ok : P3_7_1.BankOK lbank_2263_3150_684_259000 :=
  lbank_ok 2263 3150 684 259000 349051986903040 2710841192035 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev lbank_2268_3150_684_259000 : P1_7.Bank := ⟨⟨2268, 3150, 684, 259000⟩, 350779437219840, 2710841192035⟩
theorem lbank_2268_3150_684_259000_ok : P3_7_1.BankOK lbank_2268_3150_684_259000 :=
  lbank_ok 2268 3150 684 259000 350779437219840 2710841192035 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev lbank_2501_3481_756_259000 : P1_7.Bank := ⟨⟨2501, 3481, 756, 259000⟩, 471105883865088, 4042257546450⟩
theorem lbank_2501_3481_756_259000_ok : P3_7_1.BankOK lbank_2501_3481_756_259000 :=
  lbank_ok 2501 3481 756 259000 471105883865088 4042257546450 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev lbank_2739_3813_828_259000 : P1_7.Bank := ⟨⟨2739, 3813, 828, 259000⟩, 618735167078400, 5817567966359⟩
theorem lbank_2739_3813_828_259000_ok : P3_7_1.BankOK lbank_2739_3813_828_259000 :=
  lbank_ok 2739 3813 828 259000 618735167078400 5817567966359 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev lbank_2978_4145_900_259000 : P1_7.Bank := ⟨⟨2978, 4145, 900, 259000⟩, 794969684312064, 8121946626507⟩
theorem lbank_2978_4145_900_259000_ok : P3_7_1.BankOK lbank_2978_4145_900_259000 :=
  lbank_ok 2978 4145 900 259000 794969684312064 8121946626507 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cover_cons {P : ℕ → ℕ → Prop} {last first e : ℕ} {rest : List ℕ}
    (h1 : first ≤ e) (h2 : e ≤ last) (hp : P first e)
    (ht : Cover P last (e + 1) rest) : Cover P last first (e :: rest) :=
  ⟨h1, h2, hp, ht⟩

theorem lf_32_14_1 : Cover (Positive (entryOfBank lbank_2739_3813_828_259000 32 1 13 141 128720 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_32_14_2 : Cover (Positive (entryOfBank lbank_2268_3150_684_259000 32 2 12 179 257441 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_32_14_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 32 3 11 221 386162 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_32_14_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 32 4 10 291 514883 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_32_14_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 32 5 9 403 643604 211000 48000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_32_14_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 32 6 8 583 772325 211000 48000)) 2350 2332 [2343, 2350] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_32_14_7 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 32 7 7 983 901046 184000 75000)) 2350 2332 [2344, 2350] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_33_15_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 33 1 14 141 128720 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_15_2 : Cover (Positive (entryOfBank lbank_2501_3481_756_259000 33 2 13 179 257441 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_15_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 33 3 12 219 386162 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_15_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 33 4 11 285 514883 231000 28000)) 2350 2332 [2338, 2350] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_33_15_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 33 5 10 395 643604 211000 48000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_15_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 33 6 9 565 772325 211000 48000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_15_7 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 33 7 8 939 901046 184000 75000)) 2350 2332 [2338, 2350] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_34_15_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 34 1 14 127 128720 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_15_2 : Cover (Positive (entryOfBank lbank_2501_3481_756_259000 34 2 13 155 257441 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_15_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 34 3 12 189 386162 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_15_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 34 4 11 231 514883 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_15_5 : Cover (Positive (entryOfBank lbank_2739_3813_828_259000 34 5 10 307 643604 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_15_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 34 6 9 405 772325 211000 48000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_15_7 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 34 7 8 597 901046 211000 48000)) 2350 2332 [2341, 2350] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_35_15_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 35 1 14 115 128720 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_15_2 : Cover (Positive (entryOfBank lbank_2739_3813_828_259000 35 2 13 137 257441 244000 15000)) 2350 2332 [2345, 2350] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_35_15_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 35 3 12 169 386162 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_15_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 35 4 11 195 514883 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_15_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 35 5 10 245 643604 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_15_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 35 6 9 317 772325 211000 48000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_15_7 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 35 7 8 415 901046 211000 48000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_15_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 36 1 14 107 128720 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_15_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 36 2 13 125 257441 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_15_3 : Cover (Positive (entryOfBank lbank_2501_3481_756_259000 36 3 12 149 386162 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_15_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 36 4 11 171 514883 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_15_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 36 5 10 203 643604 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_15_6 : Cover (Positive (entryOfBank lbank_2739_3813_828_259000 36 6 9 257 772325 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_15_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 37 1 14 99 128720 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_15_2 : Cover (Positive (entryOfBank lbank_2739_3813_828_259000 37 2 13 113 257441 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_15_3 : Cover (Positive (entryOfBank lbank_2501_3481_756_259000 37 3 12 133 386162 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_15_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 37 4 11 153 514883 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_15_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 37 5 10 175 643604 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_15_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 37 6 9 211 772325 231000 28000)) 2350 2332 [2345, 2350] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_38_15_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 38 1 14 93 128720 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_15_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 38 2 13 105 257441 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_15_3 : Cover (Positive (entryOfBank lbank_2739_3813_828_259000 38 3 12 121 386162 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_15_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 38 4 11 139 514883 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_15_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 38 5 10 155 643604 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_15_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 38 6 9 179 772325 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_15_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 39 1 14 89 128720 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_15_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 39 2 13 99 257441 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_15_3 : Cover (Positive (entryOfBank lbank_2739_3813_828_259000 39 3 12 111 386162 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_15_4 : Cover (Positive (entryOfBank lbank_2501_3481_756_259000 39 4 11 127 514883 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_15_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 39 5 10 139 643604 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_15_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 39 6 9 155 772325 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_15_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 40 1 14 85 128720 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_15_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 40 2 13 93 257441 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_15_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 40 3 12 103 386162 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_15_4 : Cover (Positive (entryOfBank lbank_2501_3481_756_259000 40 4 11 115 514883 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_15_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 40 5 10 125 643604 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_15_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 40 6 9 137 772325 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_16_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 41 1 15 85 128720 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_16_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 41 2 14 93 257441 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_16_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 41 3 13 103 386162 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_16_4 : Cover (Positive (entryOfBank lbank_2501_3481_756_259000 41 4 12 115 514883 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_16_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 41 5 11 125 643604 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_16_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 41 6 10 135 772325 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_16_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 42 1 15 81 128720 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_16_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 42 2 14 87 257441 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_16_3 : Cover (Positive (entryOfBank lbank_2739_3813_828_259000 42 3 13 95 386162 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_16_4 : Cover (Positive (entryOfBank lbank_2501_3481_756_259000 42 4 12 105 514883 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_16_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 42 5 11 115 643604 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_16_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 43 1 15 79 128720 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_16_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 43 2 14 83 257441 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_16_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 43 3 13 91 386162 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_16_4 : Cover (Positive (entryOfBank lbank_2739_3813_828_259000 43 4 12 99 514883 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_16_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 43 5 11 107 643604 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_16_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 44 1 15 77 128720 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_16_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 44 2 14 79 257441 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_16_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 44 3 13 85 386162 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_16_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 44 4 12 93 514883 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_16_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 44 5 11 99 643604 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_17_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 46 1 16 73 128720 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_17_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 46 2 15 77 257441 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_17_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 46 3 14 81 386162 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_17_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 46 4 13 87 514883 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_17_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 46 5 12 93 643604 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_48_17_1 : Cover (Positive (entryOfBank lbank_2263_3150_684_259000 48 1 16 69 128720 251000 8000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_48_17_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 48 2 15 71 257441 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_48_17_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 48 3 14 75 386162 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_48_17_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 48 4 13 79 514883 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_48_17_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 48 5 12 81 643604 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_50_17_1 : Cover (Positive (entryOfBank lbank_2263_3150_684_259000 50 1 16 65 128720 251000 8000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_50_17_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 50 2 15 67 257441 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_50_17_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 50 3 14 69 386162 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_50_17_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 50 4 13 71 514883 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_50_17_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 50 5 12 73 643604 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_52_18_1 : Cover (Positive (entryOfBank lbank_2263_3150_684_259000 52 1 17 63 128720 251000 8000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_52_18_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 52 2 16 67 257441 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_52_18_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 52 3 15 67 386162 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_52_18_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 52 4 14 69 514883 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_52_18_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 52 5 13 69 643604 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_54_18_1 : Cover (Positive (entryOfBank lbank_2501_3481_756_259000 54 1 17 61 128720 251000 8000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_54_18_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 54 2 16 63 257441 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_54_18_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 54 3 15 63 386162 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_54_18_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 54 4 14 65 514883 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_54_18_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 54 5 13 63 643604 231000 28000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_56_18_1 : Cover (Positive (entryOfBank lbank_2739_3813_828_259000 56 1 17 59 128720 251000 8000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_56_18_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 56 2 16 61 257441 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_56_18_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 56 3 15 61 386162 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_56_18_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 56 4 14 61 514883 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_56_18_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 56 5 13 55 643604 211000 48000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_58_19_1 : Cover (Positive (entryOfBank lbank_2501_3481_756_259000 58 1 18 57 128720 251000 8000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_58_19_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 58 2 17 59 257441 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_58_19_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 58 3 16 59 386162 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_58_19_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 58 4 15 59 514883 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_60_19_1 : Cover (Positive (entryOfBank lbank_2501_3481_756_259000 60 1 18 55 128720 251000 8000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_60_19_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 60 2 17 57 257441 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_60_19_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 60 3 16 57 386162 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_60_19_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_259000 60 4 15 55 514883 244000 15000)) 2350 2332 [2350] := ⟨by decide, by decide, by decide +kernel, rfl⟩

end Koala6978.Band78B.Leaves
