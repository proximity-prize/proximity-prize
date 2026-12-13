import ProximityPrize.SubmissionLower.Band78_OrdCoreS2
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Band78D.Leaves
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

abbrev lbank_2029_2818_612_205000 : P1_7.Bank := ⟨⟨2029, 2818, 612, 205000⟩, 251247261908992, 1737052575489⟩
theorem lbank_2029_2818_612_205000_ok : P3_7_1.BankOK lbank_2029_2818_612_205000 :=
  lbank_ok 2029 2818 612 205000 251247261908992 1737052575489 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev lbank_2263_3150_684_205000 : P1_7.Bank := ⟨⟨2263, 3150, 684, 205000⟩, 349051986903040, 2710841192035⟩
theorem lbank_2263_3150_684_205000_ok : P3_7_1.BankOK lbank_2263_3150_684_205000 :=
  lbank_ok 2263 3150 684 205000 349051986903040 2710841192035 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev lbank_2501_3481_756_205000 : P1_7.Bank := ⟨⟨2501, 3481, 756, 205000⟩, 471105883865088, 4042257546450⟩
theorem lbank_2501_3481_756_205000_ok : P3_7_1.BankOK lbank_2501_3481_756_205000 :=
  lbank_ok 2501 3481 756 205000 471105883865088 4042257546450 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev lbank_2507_3481_756_205000 : P1_7.Bank := ⟨⟨2507, 3481, 756, 205000⟩, 473637818204160, 4042257546450⟩
theorem lbank_2507_3481_756_205000_ok : P3_7_1.BankOK lbank_2507_3481_756_205000 :=
  lbank_ok 2507 3481 756 205000 473637818204160 4042257546450 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev lbank_2739_3813_828_205000 : P1_7.Bank := ⟨⟨2739, 3813, 828, 205000⟩, 618735167078400, 5817567966359⟩
theorem lbank_2739_3813_828_205000_ok : P3_7_1.BankOK lbank_2739_3813_828_205000 :=
  lbank_ok 2739 3813 828 205000 618735167078400 5817567966359 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev lbank_2978_4145_900_205000 : P1_7.Bank := ⟨⟨2978, 4145, 900, 205000⟩, 794969684312064, 8121946626507⟩
theorem lbank_2978_4145_900_205000_ok : P3_7_1.BankOK lbank_2978_4145_900_205000 :=
  lbank_ok 2978 4145 900 205000 794969684312064 8121946626507 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem cover_cons {P : ℕ → ℕ → Prop} {last first e : ℕ} {rest : List ℕ}
    (h1 : first ≤ e) (h2 : e ≤ last) (hp : P first e)
    (ht : Cover P last (e + 1) rest) : Cover P last first (e :: rest) :=
  ⟨h1, h2, hp, ht⟩

theorem lf_31_14_1 : Cover (Positive (entryOfBank lbank_2739_3813_828_205000 31 1 13 149 128564 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_31_14_2 : Cover (Positive (entryOfBank lbank_2263_3150_684_205000 31 2 12 193 257129 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_31_14_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 31 3 11 241 385694 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_31_14_4 : Cover (Positive (entryOfBank lbank_2501_3481_756_205000 31 4 10 327 514259 177000 28000)) 2506 2427 [2435, 2506] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_31_14_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 31 5 9 467 642824 157000 48000)) 2506 2427 [2466, 2506] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_31_14_6 : Cover (Positive (entryOfBank lbank_2739_3813_828_205000 31 6 8 741 771389 157000 48000)) 2506 2427 [2431, 2506] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_31_14_7 : Cover (Positive (entryOfBank lbank_2501_3481_756_205000 31 7 7 1437 899954 136667 68333)) 2506 2427 [2439, 2506] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_32_14_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 32 1 13 133 128564 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_32_14_2 : Cover (Positive (entryOfBank lbank_2501_3481_756_205000 32 2 12 165 257129 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_32_14_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 32 3 11 203 385694 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_32_14_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 32 4 10 255 514259 177000 28000)) 2506 2427 [2457, 2506] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_32_14_5 : Cover (Positive (entryOfBank lbank_2501_3481_756_205000 32 5 9 349 642824 177000 28000)) 2506 2427 [2469, 2506] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_32_14_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 32 6 8 481 771389 157000 48000)) 2506 2427 [2440, 2506] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_32_14_7 : Cover (Positive (entryOfBank lbank_2501_3481_756_205000 32 7 7 773 899954 157000 48000)) 2506 2427 [2449, 2506] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_33_14_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 33 1 13 119 128564 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_14_2 : Cover (Positive (entryOfBank lbank_2501_3481_756_205000 33 2 12 143 257129 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_14_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 33 3 11 177 385694 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_14_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 33 4 10 209 514259 177000 28000)) 2506 2427 [2456, 2506] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_33_14_5 : Cover (Positive (entryOfBank lbank_2739_3813_828_205000 33 5 9 269 642824 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_14_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 33 6 8 357 771389 157000 48000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_33_14_7 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 33 7 7 495 899954 157000 48000)) 2506 2427 [2430, 2506] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_34_14_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 34 1 13 109 128564 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_14_2 : Cover (Positive (entryOfBank lbank_2739_3813_828_205000 34 2 12 129 257129 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_14_3 : Cover (Positive (entryOfBank lbank_2263_3150_684_205000 34 3 11 153 385694 190000 15000)) 2506 2427 [2450, 2506] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_34_14_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 34 4 10 179 514259 177000 28000)) 2506 2427 [2495, 2506] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_34_14_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 34 5 9 219 642824 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_34_14_6 : Cover (Positive (entryOfBank lbank_2501_3481_756_205000 34 6 8 279 771389 177000 28000)) 2506 2427 [2470, 2506] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_35_14_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 35 1 13 101 128564 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_14_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 35 2 12 117 257129 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_14_3 : Cover (Positive (entryOfBank lbank_2501_3481_756_205000 35 3 11 137 385694 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_14_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 35 4 10 159 514259 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_14_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 35 5 9 183 642824 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_35_14_6 : Cover (Positive (entryOfBank lbank_2739_3813_828_205000 35 6 8 225 771389 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_15_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 36 1 14 101 128564 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_15_2 : Cover (Positive (entryOfBank lbank_2739_3813_828_205000 36 2 13 115 257129 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_15_3 : Cover (Positive (entryOfBank lbank_2501_3481_756_205000 36 3 12 135 385694 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_15_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 36 4 11 157 514259 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_15_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 36 5 10 181 642824 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_36_15_6 : Cover (Positive (entryOfBank lbank_2739_3813_828_205000 36 6 9 221 771389 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_15_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 37 1 14 95 128564 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_15_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 37 2 13 107 257129 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_15_3 : Cover (Positive (entryOfBank lbank_2501_3481_756_205000 37 3 12 121 385694 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_15_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 37 4 11 141 514259 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_15_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 37 5 10 157 642824 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_37_15_6 : Cover (Positive (entryOfBank lbank_2739_3813_828_205000 37 6 9 183 771389 177000 28000)) 2506 2427 [2468, 2506] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_38_15_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 38 1 14 89 128564 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_15_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 38 2 13 99 257129 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_15_3 : Cover (Positive (entryOfBank lbank_2739_3813_828_205000 38 3 12 111 385694 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_15_4 : Cover (Positive (entryOfBank lbank_2263_3150_684_205000 38 4 11 127 514259 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_15_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 38 5 10 139 642824 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_38_15_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 38 6 9 157 771389 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_15_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 39 1 14 85 128564 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_15_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 39 2 13 93 257129 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_15_3 : Cover (Positive (entryOfBank lbank_2739_3813_828_205000 39 3 12 103 385694 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_15_4 : Cover (Positive (entryOfBank lbank_2501_3481_756_205000 39 4 11 115 514259 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_39_15_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 39 5 10 125 642824 177000 28000)) 2506 2427 [2459, 2506] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_39_15_6 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 39 6 9 137 771389 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_15_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 40 1 14 81 128564 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_15_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 40 2 13 87 257129 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_15_3 : Cover (Positive (entryOfBank lbank_2739_3813_828_205000 40 3 12 95 385694 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_15_4 : Cover (Positive (entryOfBank lbank_2501_3481_756_205000 40 4 11 105 514259 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_40_15_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 40 5 10 115 642824 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_15_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 41 1 14 79 128564 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_15_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 41 2 13 83 257129 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_15_3 : Cover (Positive (entryOfBank lbank_2739_3813_828_205000 41 3 12 89 385694 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_41_15_4 : Cover (Positive (entryOfBank lbank_2501_3481_756_205000 41 4 11 97 514259 190000 15000)) 2506 2427 [2491, 2506] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_41_15_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 41 5 10 105 642824 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_15_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 42 1 14 75 128564 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_15_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 42 2 13 79 257129 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_15_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 42 3 12 85 385694 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_15_4 : Cover (Positive (entryOfBank lbank_2739_3813_828_205000 42 4 11 91 514259 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_42_15_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 42 5 10 99 642824 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_16_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 43 1 15 75 128564 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_16_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 43 2 14 79 257129 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_16_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 43 3 13 85 385694 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_16_4 : Cover (Positive (entryOfBank lbank_2739_3813_828_205000 43 4 12 91 514259 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_43_16_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 43 5 11 97 642824 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_16_1 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 44 1 15 73 128564 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_16_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 44 2 14 75 257129 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_16_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 44 3 13 81 385694 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_16_4 : Cover (Positive (entryOfBank lbank_2739_3813_828_205000 44 4 12 85 514259 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_44_16_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 44 5 11 91 642824 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_16_1 : Cover (Positive (entryOfBank lbank_2263_3150_684_205000 46 1 15 67 128564 197000 8000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_16_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 46 2 14 71 257129 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_16_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 46 3 13 73 385694 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_16_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 46 4 12 77 514259 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_46_16_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 46 5 11 79 642824 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_48_16_1 : Cover (Positive (entryOfBank lbank_2263_3150_684_205000 48 1 15 63 128564 197000 8000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_48_16_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 48 2 14 67 257129 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_48_16_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 48 3 13 69 385694 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_48_16_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 48 4 12 71 514259 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_48_16_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 48 5 11 71 642824 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_50_17_1 : Cover (Positive (entryOfBank lbank_2263_3150_684_205000 50 1 16 61 128564 197000 8000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_50_17_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 50 2 15 65 257129 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_50_17_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 50 3 14 65 385694 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_50_17_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 50 4 13 67 514259 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_50_17_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 50 5 12 67 642824 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_52_17_1 : Cover (Positive (entryOfBank lbank_2501_3481_756_205000 52 1 16 59 128564 197000 8000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_52_17_2 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 52 2 15 61 257129 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_52_17_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 52 3 14 61 385694 190000 15000)) 2506 2427 [2477, 2506] := cover_cons (by decide) (by decide) (by decide +kernel) (⟨by decide, by decide, by decide +kernel, rfl⟩)
theorem lf_52_17_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 52 4 13 63 514259 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_52_17_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 52 5 12 59 642824 177000 28000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_54_18_1 : Cover (Positive (entryOfBank lbank_2507_3481_756_205000 54 1 17 57 128564 197000 8000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_54_18_2 : Cover (Positive (entryOfBank lbank_2029_2818_612_205000 54 2 16 59 257129 197000 8000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_54_18_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 54 3 15 61 385694 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_54_18_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 54 4 14 61 514259 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_54_18_5 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 54 5 13 53 642824 157000 48000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_56_18_1 : Cover (Positive (entryOfBank lbank_2501_3481_756_205000 56 1 17 55 128564 197000 8000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_56_18_2 : Cover (Positive (entryOfBank lbank_2263_3150_684_205000 56 2 16 57 257129 197000 8000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_56_18_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 56 3 15 57 385694 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_56_18_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 56 4 14 57 514259 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_58_18_1 : Cover (Positive (entryOfBank lbank_2501_3481_756_205000 58 1 17 53 128564 197000 8000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_58_18_2 : Cover (Positive (entryOfBank lbank_2263_3150_684_205000 58 2 16 55 257129 197000 8000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_58_18_3 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 58 3 15 55 385694 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem lf_58_18_4 : Cover (Positive (entryOfBank lbank_2978_4145_900_205000 58 4 14 53 514259 190000 15000)) 2506 2427 [2506] := ⟨by decide, by decide, by decide +kernel, rfl⟩

end Koala6978.Band78D.Leaves
