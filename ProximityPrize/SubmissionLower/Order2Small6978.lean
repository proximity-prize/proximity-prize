import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Order2PeelBridge
import ProximityPrize.SubmissionLower.Order2JacobianEscape

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

/-!
# Compact `ExactPeelRankD2`-Powered Order-2 Banks for `69.78`b (`A = 179,652`)

Wires `Order2PeelBridge.evaluated2_sum_ge_peel` (`peelLB 2 56 77 21 = 148,302`,
`peelLB 2 60 82 23 = 199,368`, `peelLB 2 68 93 25 = 301,847`, and
`peelLB 2 78 107 29 = 520,200`) into the Order-2 jet CRT pole-bank escape machinery
via the parametric `escape_of_supply_gt_avoid2` theorem.
-/

namespace Koala6978.Order2Small

open Koala6971.Order2
open Koala6974.Order2Peel
open ProximityPrize.SubmissionLower.PeelRankLB

section ComputableMoments6974

private def sumPow2S (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => f a
  | d + 1 => sumPow2S f a d + sumPow2S f (a + 2 ^ d) d

private theorem sumPow2S_eq (f : ℕ → ℕ) (d : ℕ) : ∀ a,
    sumPow2S f a d = ∑ j ∈ Finset.range (2 ^ d), f (a + j) := by
  induction d with
  | zero => intro a; simp [sumPow2S]
  | succ d ih =>
    intro a
    rw [sumPow2S, ih a, ih (a + 2 ^ d), pow_succ, mul_two, Finset.sum_range_add]
    congr 1; apply Finset.sum_congr rfl; intro j _; rw [Nat.add_assoc]

private def sumRangeS (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRangeS f n + f n

private theorem sumRangeS_eq (f : ℕ → ℕ) (n : ℕ) :
    sumRangeS f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRangeS, ih, Finset.sum_range_succ]

-- 78 = 64 + 8 + 4 + 2
private def sum78 (f : ℕ → ℕ) : ℕ :=
  sumPow2S f 0 6 + sumPow2S f 64 3 + sumPow2S f 72 2 + sumPow2S f 76 1

private theorem sum78_eq (f : ℕ → ℕ) :
    sum78 f = ∑ q ∈ Finset.range 78, f q := by
  unfold sum78
  rw [sumPow2S_eq, sumPow2S_eq, sumPow2S_eq, sumPow2S_eq]
  change (∑ j ∈ Finset.range 64, f (0 + j)) + (∑ j ∈ Finset.range 8, f (64 + j)) +
      (∑ j ∈ Finset.range 4, f (72 + j)) + (∑ j ∈ Finset.range 2, f (76 + j)) =
    ∑ q ∈ Finset.range (64 + (8 + (4 + 2))), f q
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  simp only [Nat.zero_add, ← Nat.add_assoc]

-- 83 = 64 + 16 + 2 + 1
private def sum83 (f : ℕ → ℕ) : ℕ :=
  sumPow2S f 0 6 + sumPow2S f 64 4 + sumPow2S f 80 1 + sumPow2S f 82 0

private theorem sum83_eq (f : ℕ → ℕ) :
    sum83 f = ∑ q ∈ Finset.range 83, f q := by
  unfold sum83
  rw [sumPow2S_eq, sumPow2S_eq, sumPow2S_eq, sumPow2S_eq]
  change (∑ j ∈ Finset.range 64, f (0 + j)) + (∑ j ∈ Finset.range 16, f (64 + j)) +
      (∑ j ∈ Finset.range 2, f (80 + j)) + (∑ j ∈ Finset.range 1, f (82 + j)) =
    ∑ q ∈ Finset.range (64 + (16 + (2 + 1))), f q
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  simp only [Nat.zero_add, ← Nat.add_assoc]

-- 94 = 64 + 16 + 8 + 4 + 2
private def sum94 (f : ℕ → ℕ) : ℕ :=
  sumPow2S f 0 6 + sumPow2S f 64 4 + sumPow2S f 80 3 + sumPow2S f 88 2 + sumPow2S f 92 1

private theorem sum94_eq (f : ℕ → ℕ) :
    sum94 f = ∑ q ∈ Finset.range 94, f q := by
  unfold sum94
  rw [sumPow2S_eq, sumPow2S_eq, sumPow2S_eq, sumPow2S_eq, sumPow2S_eq]
  change (∑ j ∈ Finset.range 64, f (0 + j)) + (∑ j ∈ Finset.range 16, f (64 + j)) +
      (∑ j ∈ Finset.range 8, f (80 + j)) + (∑ j ∈ Finset.range 4, f (88 + j)) +
      (∑ j ∈ Finset.range 2, f (92 + j)) =
    ∑ q ∈ Finset.range (64 + (16 + (8 + (4 + 2)))), f q
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  simp only [Nat.zero_add, ← Nat.add_assoc]

-- 108 = 64 + 32 + 8 + 4
private def sum108 (f : ℕ → ℕ) : ℕ :=
  sumPow2S f 0 6 + sumPow2S f 64 5 + sumPow2S f 96 3 + sumPow2S f 104 2

private theorem sum108_eq (f : ℕ → ℕ) :
    sum108 f = ∑ q ∈ Finset.range 108, f q := by
  unfold sum108
  rw [sumPow2S_eq, sumPow2S_eq, sumPow2S_eq, sumPow2S_eq]
  change (∑ j ∈ Finset.range 64, f (0 + j)) + (∑ j ∈ Finset.range 32, f (64 + j)) +
      (∑ j ∈ Finset.range 8, f (96 + j)) + (∑ j ∈ Finset.range 4, f (104 + j)) =
    ∑ q ∈ Finset.range (64 + (32 + (8 + 4))), f q
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  simp only [Nat.zero_add, ← Nat.add_assoc]

/-! #### Exact Moments for `(m = 60, B = 82, J = 23)` -/

theorem sumSlots2_82_23 : sumSlots2 82 23 = 11154 := by
  have h1 : sumSlots2 82 23 =
      sum83 (fun q => sumRangeS (fun r => slotCount2 q r) (min 23 (2 * q) + 1)) := by
    rw [sum83_eq]; unfold sumSlots2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumOrd2_82_23 : sumOrd2 82 23 = 165126 := by
  have h1 : sumOrd2 82 23 =
      sum83 (fun q => sumRangeS (fun r => slotCount2 q r * r) (min 23 (2 * q) + 1)) := by
    rw [sum83_eq]; unfold sumOrd2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumDeg2_82_23 : sumDeg2 82 23 = 519428 := by
  have h1 : sumDeg2 82 23 =
      sum83 (fun q => sumRangeS (fun r => slotCount2 q r * q) (min 23 (2 * q) + 1)) := by
    rw [sum83_eq]; unfold sumDeg2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem poleMoment2_82_23 : poleMoment2 82 23 = 27987102 := by
  have h1 : poleMoment2 82 23 =
      sum83 (fun q => (82 + 23 - q) * (82 - q) *
        sumRangeS (fun r => slotCount2 q r) (min 23 (2 * q) + 1)) := by
    rw [sum83_eq]; unfold poleMoment2 gradeCount2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumJetBC2_82_23 : sumJetBC2 82 23 = 124228 := by
  rw [sumJetBC2_eq_formula]
  have h1 : sumJetBC2Formula 82 23 =
      sum83 (fun q => sumRangeS (fun e2 =>
        sumRangeS (fun e1 => e1 + e2) (min (q - e2) (23 - 2 * e2) + 1)) (min q 11 + 1)) := by
    rw [sum83_eq]; unfold sumJetBC2Formula
    apply Finset.sum_congr rfl; intro q _
    rw [sumRangeS_eq]
    apply Finset.sum_congr rfl; intro e2 _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

/-! #### Exact Moments for `(m = 78, B = 107, J = 29)` -/

theorem sumSlots2_107_29 : sumSlots2 107 29 = 22440 := by
  have h1 : sumSlots2 107 29 =
      sum108 (fun q => sumRangeS (fun r => slotCount2 q r) (min 29 (2 * q) + 1)) := by
    rw [sum108_eq]; unfold sumSlots2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumOrd2_107_29 : sumOrd2 107 29 = 420520 := by
  have h1 : sumOrd2 107 29 =
      sum108 (fun q => sumRangeS (fun r => slotCount2 q r * r) (min 29 (2 * q) + 1)) := by
    rw [sum108_eq]; unfold sumOrd2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumDeg2_107_29 : sumDeg2 107 29 = 1358440 := by
  have h1 : sumDeg2 107 29 =
      sum108 (fun q => sumRangeS (fun r => slotCount2 q r * q) (min 29 (2 * q) + 1)) := by
    rw [sum108_eq]; unfold sumDeg2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem poleMoment2_107_29 : poleMoment2 107 29 = 95474200 := by
  have h1 : poleMoment2 107 29 =
      sum108 (fun q => (107 + 29 - q) * (107 - q) *
        sumRangeS (fun r => slotCount2 q r) (min 29 (2 * q) + 1)) := by
    rw [sum108_eq]; unfold poleMoment2 gradeCount2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumJetBC2_107_29 : sumJetBC2 107 29 = 315800 := by
  rw [sumJetBC2_eq_formula]
  have h1 : sumJetBC2Formula 107 29 =
      sum108 (fun q => sumRangeS (fun e2 =>
        sumRangeS (fun e1 => e1 + e2) (min (q - e2) (29 - 2 * e2) + 1)) (min q 14 + 1)) := by
    rw [sum108_eq]; unfold sumJetBC2Formula
    apply Finset.sum_congr rfl; intro q _
    rw [sumRangeS_eq]
    apply Finset.sum_congr rfl; intro e2 _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

/-! #### Exact Moments for `(m = 56, B = 77, J = 21)` -/

theorem sumSlots2_77_21 : sumSlots2 77 21 = 8910 := by
  have h1 : sumSlots2 77 21 =
      sum78 (fun q => sumRangeS (fun r => slotCount2 q r) (min 21 (2 * q) + 1)) := by
    rw [sum78_eq]; unfold sumSlots2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumOrd2_77_21 : sumOrd2 77 21 = 120362 := by
  have h1 : sumOrd2 77 21 =
      sum78 (fun q => sumRangeS (fun r => slotCount2 q r * r) (min 21 (2 * q) + 1)) := by
    rw [sum78_eq]; unfold sumOrd2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumDeg2_77_21 : sumDeg2 77 21 = 388366 := by
  have h1 : sumDeg2 77 21 =
      sum78 (fun q => sumRangeS (fun r => slotCount2 q r * q) (min 21 (2 * q) + 1)) := by
    rw [sum78_eq]; unfold sumDeg2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem poleMoment2_77_21 : poleMoment2 77 21 = 19678450 := by
  have h1 : poleMoment2 77 21 =
      sum78 (fun q => (77 + 21 - q) * (77 - q) *
        sumRangeS (fun r => slotCount2 q r) (min 21 (2 * q) + 1)) := by
    rw [sum78_eq]; unfold poleMoment2 gradeCount2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumJetBC2_77_21 : sumJetBC2 77 21 = 90662 := by
  rw [sumJetBC2_eq_formula]
  have h1 : sumJetBC2Formula 77 21 =
      sum78 (fun q => sumRangeS (fun e2 =>
        sumRangeS (fun e1 => e1 + e2) (min (q - e2) (21 - 2 * e2) + 1)) (min q 10 + 1)) := by
    rw [sum78_eq]; unfold sumJetBC2Formula
    apply Finset.sum_congr rfl; intro q _
    rw [sumRangeS_eq]
    apply Finset.sum_congr rfl; intro e2 _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

/-! #### Exact Moments for `(m = 68, B = 93, J = 25)` -/

theorem sumSlots2_93_25 : sumSlots2 93 25 = 14833 := by
  have h1 : sumSlots2 93 25 =
      sum94 (fun q => sumRangeS (fun r => slotCount2 q r) (min 25 (2 * q) + 1)) := by
    rw [sum94_eq]; unfold sumSlots2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumOrd2_93_25 : sumOrd2 93 25 = 239239 := by
  have h1 : sumOrd2 93 25 =
      sum94 (fun q => sumRangeS (fun r => slotCount2 q r * r) (min 25 (2 * q) + 1)) := by
    rw [sum94_eq]; unfold sumOrd2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumDeg2_93_25 : sumDeg2 93 25 = 779688 := by
  have h1 : sumDeg2 93 25 =
      sum94 (fun q => sumRangeS (fun r => slotCount2 q r * q) (min 25 (2 * q) + 1)) := by
    rw [sum94_eq]; unfold sumDeg2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem poleMoment2_93_25 : poleMoment2 93 25 = 47679996 := by
  have h1 : poleMoment2 93 25 =
      sum94 (fun q => (93 + 25 - q) * (93 - q) *
        sumRangeS (fun r => slotCount2 q r) (min 25 (2 * q) + 1)) := by
    rw [sum94_eq]; unfold poleMoment2 gradeCount2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumJetBC2_93_25 : sumJetBC2 93 25 = 179907 := by
  rw [sumJetBC2_eq_formula]
  have h1 : sumJetBC2Formula 93 25 =
      sum94 (fun q => sumRangeS (fun e2 =>
        sumRangeS (fun e1 => e1 + e2) (min (q - e2) (25 - 2 * e2) + 1)) (min q 12 + 1)) := by
    rw [sum94_eq]; unfold sumJetBC2Formula
    apply Finset.sum_congr rfl; intro q _
    rw [sumRangeS_eq]
    apply Finset.sum_congr rfl; intro e2 _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

/-! #### Supply > Avoidance Theorems on `[2256, 2645]` via `ExactPeelRankD2` -/

/-- **Optimal Compact Bank `(60, 82, 23, U = 1,040)` Supply > Avoidance across ALL `2256 ≤ h ≤ 2645` (`A = 179,691`, `W = 10,781,459`).** -/
theorem supply_gt_avoid2_60_6974 {h : ℕ} (hlo : 2256 ≤ h) (hhi : h ≤ 2645)
    {D : K1_14_1.PoleData h} (Crt : K1_14_1.CRTLift D) (word : K1.I → K1_14.L) :
    3 * h * K1_14.triangle 1040 * sumJetBC2 82 23 <
      ∑ k ∈ Finset.range 10781460, Module.finrank K1_14.FX (evaluated2 Crt word 60 82 23 1040 k) := by
  have hw : rawWidthCond2 h 82 23 10781459 := by
    intro q hq r _
    have hmul : q * (131071 - h) ≤ 82 * (131071 - 2256) := Nat.mul_le_mul hq (by omega)
    omega
  have hge := evaluated2_sum_ge_peel (hpos := by omega) (hchar := by change h < 2130706433; omega)
    (hhi := by omega) Crt word (m := 60) (U := 1040) hw
  have hvol := rawSlotVolume2_eq hw
  rw [sumSlots2_82_23, sumOrd2_82_23, sumDeg2_82_23] at hvol
  unfold rawVolume2 at hge
  rw [peelLB_60_82_23, poleMoment2_82_23] at hge
  rw [sumJetBC2_82_23]
  have hcardI : Fintype.card K1.I = 262144 := Fintype.card_fin (2 ^ 18)
  have htri : K1_14.triangle 1040 = 542361 := by unfold K1_14.triangle; norm_num
  rw [hcardI, show (10781459 + 1 : ℕ) = 10781460 from rfl] at hge
  rw [htri] at hge ⊢
  omega

/-- **Upper-Band Sharpened Bank `(60, 82, 23, U = 1,034)` Supply > Avoidance across `2291 ≤ h ≤ 2645` (`A = 179,691`).** -/
theorem supply_gt_avoid2_60_6974U {h : ℕ} (hlo : 2291 ≤ h) (hhi : h ≤ 2645)
    {D : K1_14_1.PoleData h} (Crt : K1_14_1.CRTLift D) (word : K1.I → K1_14.L) :
    3 * h * K1_14.triangle 1034 * sumJetBC2 82 23 <
      ∑ k ∈ Finset.range 10781460, Module.finrank K1_14.FX (evaluated2 Crt word 60 82 23 1034 k) := by
  have hw : rawWidthCond2 h 82 23 10781459 := by
    intro q hq r _
    have hmul : q * (131071 - h) ≤ 82 * (131071 - 2291) := Nat.mul_le_mul hq (by omega)
    omega
  have hge := evaluated2_sum_ge_peel (hpos := by omega) (hchar := by change h < 2130706433; omega)
    (hhi := by omega) Crt word (m := 60) (U := 1034) hw
  have hvol := rawSlotVolume2_eq hw
  rw [sumSlots2_82_23, sumOrd2_82_23, sumDeg2_82_23] at hvol
  unfold rawVolume2 at hge
  rw [peelLB_60_82_23, poleMoment2_82_23] at hge
  rw [sumJetBC2_82_23]
  have hcardI : Fintype.card K1.I = 262144 := Fintype.card_fin (2 ^ 18)
  have htri : K1_14.triangle 1034 = 536130 := by unfold K1_14.triangle; norm_num
  rw [hcardI, show (10781459 + 1 : ℕ) = 10781460 from rfl] at hge
  rw [htri] at hge ⊢
  omega

/-- **Drop-In Bank `(78, 107, 29, U = 851)` Supply > Avoidance across ALL `2256 ≤ h ≤ 2645` (`A = 179,691`, `W = 14,015,897`).** -/
theorem supply_gt_avoid2_78_6974 {h : ℕ} (hlo : 2256 ≤ h) (hhi : h ≤ 2645)
    {D : K1_14_1.PoleData h} (Crt : K1_14_1.CRTLift D) (word : K1.I → K1_14.L) :
    3 * h * K1_14.triangle 851 * sumJetBC2 107 29 <
      ∑ k ∈ Finset.range 14015898, Module.finrank K1_14.FX (evaluated2 Crt word 78 107 29 851 k) := by
  have hw : rawWidthCond2 h 107 29 14015897 := by
    intro q hq r _
    have hmul : q * (131071 - h) ≤ 107 * (131071 - 2256) := Nat.mul_le_mul hq (by omega)
    omega
  have hge := evaluated2_sum_ge_peel (hpos := by omega) (hchar := by change h < 2130706433; omega)
    (hhi := by omega) Crt word (m := 78) (U := 851) hw
  have hvol := rawSlotVolume2_eq hw
  rw [sumSlots2_107_29, sumOrd2_107_29, sumDeg2_107_29] at hvol
  unfold rawVolume2 at hge
  rw [peelLB_78_107_29, poleMoment2_107_29] at hge
  rw [sumJetBC2_107_29]
  have hcardI : Fintype.card K1.I = 262144 := Fintype.card_fin (2 ^ 18)
  have htri : K1_14.triangle 851 = 363378 := by unfold K1_14.triangle; norm_num
  rw [hcardI, show (14015897 + 1 : ℕ) = 14015898 from rfl] at hge
  rw [htri] at hge ⊢
  omega

end ComputableMoments6974

/-! ### Parametric Jacobian-Escape Engine & Instantiations for `69.74`b -/

noncomputable section

open K1 (I K p)
open K1_14 (L FX Seeds Jet)
open K1_14_1 (PoleData CRTLift)
open scoped BigOperators

private def jet2Filt6974 (B J U k : ℕ) : Submodule FX Jet2 where
  carrier := {P | ∀ e u, (P.coeff e).coeff u ≠ 0 →
    grade2 e ≤ B ∧ jetOrder2 e ≤ J ∧ K1_14_1.seedWeight u ≤ U ∧ e 1 + e 2 < k}
  zero_mem' := fun _ _ h => by simp at h
  add_mem' := fun {P Q} hP hQ e u h => by
    have hadd : ((P + Q).coeff e).coeff u = (P.coeff e).coeff u + (Q.coeff e).coeff u := by
      rw [show (P + Q).coeff e = P.coeff e + Q.coeff e from Finsupp.add_apply _ _ _]
      exact Finsupp.add_apply _ _ _
    rw [hadd] at h
    by_cases hp : (P.coeff e).coeff u ≠ 0
    · exact hP e u hp
    · push Not at hp; rw [hp, zero_add] at h; exact hQ e u h
  smul_mem' := fun c P hP e u h => by
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul] at h
    exact hP e u (right_ne_zero_of_mul h)

private theorem jet2Filt6974_finite (B J U k : ℕ) : Module.Finite FX (jet2Filt6974 B J U k) := by
  let idx := (jetExpFinset B J).filter (fun e => e 1 + e 2 < k) ×ˢ seedExpFinset U
  let f : jet2Filt6974 B J U k →ₗ[FX] (idx → FX) :=
    LinearMap.pi fun x =>
      ((MvPolynomial.lcoeff FX x.1.2).comp ((MvPolynomial.lcoeff Seeds x.1.1).restrictScalars FX)).comp
        (jet2Filt6974 B J U k).subtype
  apply Module.Finite.of_injective f
  intro P Q hPQ
  apply Subtype.ext; apply MvPolynomial.ext; intro e; apply MvPolynomial.ext; intro u
  by_cases hmem : (e, u) ∈ idx
  · exact congrFun hPQ ⟨(e, u), hmem⟩
  · have hP0 : (P.1.coeff e).coeff u = 0 := by
      by_contra hne
      have h := P.2 e u hne
      exact hmem (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_jetExpFinset.mpr ⟨h.1, h.2.1⟩, h.2.2.2⟩,
        mem_seedExpFinset.mpr h.2.2.1⟩)
    have hQ0 : (Q.1.coeff e).coeff u = 0 := by
      by_contra hne
      have h := Q.2 e u hne
      exact hmem (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_jetExpFinset.mpr ⟨h.1, h.2.1⟩, h.2.2.2⟩,
        mem_seedExpFinset.mpr h.2.2.1⟩)
    rw [hP0, hQ0]

private theorem finrank_jet2Filt6974_step (B J U k : ℕ) (V : Submodule FX Jet2) :
    Module.finrank FX (V ⊓ jet2Filt6974 B J U (k + 1) : Submodule FX Jet2) -
      Module.finrank FX (V ⊓ jet2Filt6974 B J U k : Submodule FX Jet2) ≤
    K1_14.triangle U * ((jetExpFinset B J).filter (fun e => e 1 + e 2 = k)).card := by
  have : Module.Finite FX (jet2Filt6974 B J U (k + 1)) := jet2Filt6974_finite B J U (k + 1)
  have : IsNoetherian FX (jet2Filt6974 B J U (k + 1)) := isNoetherian_of_isNoetherianRing_of_finite FX _
  have : Module.Finite FX (V ⊓ jet2Filt6974 B J U (k + 1) : Submodule FX Jet2) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_right) (Submodule.inclusion_injective inf_le_right)
  have : Module.Finite FX (jet2Filt6974 B J U k) := jet2Filt6974_finite B J U k
  have : IsNoetherian FX (jet2Filt6974 B J U k) := isNoetherian_of_isNoetherianRing_of_finite FX _
  have : Module.Finite FX (V ⊓ jet2Filt6974 B J U k : Submodule FX Jet2) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_right) (Submodule.inclusion_injective inf_le_right)
  let slice := ((jetExpFinset B J).filter (fun e => e 1 + e 2 = k)) ×ˢ seedExpFinset U
  let proj : (V ⊓ jet2Filt6974 B J U (k + 1) : Submodule FX Jet2) →ₗ[FX] (slice → FX) :=
    LinearMap.pi fun x =>
      ((MvPolynomial.lcoeff FX x.1.2).comp ((MvPolynomial.lcoeff Seeds x.1.1).restrictScalars FX)).comp
        (V ⊓ jet2Filt6974 B J U (k + 1) : Submodule FX Jet2).subtype
  have hker_le : Module.finrank FX (LinearMap.ker proj) ≤
      Module.finrank FX (V ⊓ jet2Filt6974 B J U k : Submodule FX Jet2) := by
    let g : LinearMap.ker proj →ₗ[FX] (V ⊓ jet2Filt6974 B J U k : Submodule FX Jet2) :=
      { toFun := fun P =>
          ⟨P.1.1, P.1.2.1, fun e u hne => by
            have h := P.1.2.2 e u hne
            refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
            by_contra hge
            have heq : e 1 + e 2 = k := by omega
            have hmem : (e, u) ∈ slice :=
              Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_jetExpFinset.mpr ⟨h.1, h.2.1⟩, heq⟩,
                mem_seedExpFinset.mpr h.2.2.1⟩
            exact hne (congrFun (LinearMap.mem_ker.mp P.2) ⟨(e, u), hmem⟩)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective g := fun a b hab => by
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun x : ↥(V ⊓ jet2Filt6974 B J U k : Submodule FX Jet2) => (x : Jet2)) hab
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hrange_le : Module.finrank FX (LinearMap.range proj) ≤
      K1_14.triangle U * ((jetExpFinset B J).filter (fun e => e 1 + e 2 = k)).card := by
    refine (Submodule.finrank_le (LinearMap.range proj)).trans ?_
    rw [Module.finrank_pi, Fintype.card_coe, Finset.card_product, card_seedExpFinset, mul_comm]
  have hnull := LinearMap.finrank_range_add_finrank_ker proj
  omega

/-- Parametric Case-A Jacobian escape from ANY strict supply-vs-avoidance inequality. -/
theorem escape_of_supply_gt_avoid2 {h m B J U Wmax : ℕ}
    (hJp : J < p) (hWsmall : 3 * h * J ≤ Wmax)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (hsup : 3 * h * K1_14.triangle U * sumJetBC2 B J <
      ∑ W ∈ Finset.range Wmax, Module.finrank FX (evaluated2 Crt word m B J U W))
    (G : Jet) (hJ : jacDet G ≠ 0) :
    ∃ W < Wmax, ∃ Q ∈ complete2 Crt word m B J U W,
      substEval2 G (centerEval2 Q) ≠ 0 := by
  by_contra! hall
  have hall_eval : ∀ W < Wmax, ∀ P ∈ evaluated2 Crt word m B J U W,
      substEval2 G P = 0 := by
    intro W hW P hP
    refine Submodule.span_induction (p := fun P _ => substEval2 G P = 0) ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨Q, hQ, rfl⟩; exact hall W hW Q hQ
    · exact map_zero _
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro c x _ hx
      have hsmul : c • x = MvPolynomial.C (MvPolynomial.C c) * x := by
        apply MvPolynomial.ext; intro e; apply MvPolynomial.ext; intro u
        simp [MvPolynomial.coeff_C_mul]
      rw [hsmul, map_mul, hx, mul_zero]
  have hW_tele (W : ℕ) :
      Module.finrank FX (evaluated2 Crt word m B J U W) =
        ∑ k ∈ Finset.range (J + 1),
          (Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
              Submodule FX Jet2) -
            Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k :
              Submodule FX Jet2)) := by
    let f (k : ℕ) := Module.finrank FX
      (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k : Submodule FX Jet2)
    have hmono : ∀ k, f k ≤ f (k + 1) := by
      intro k
      have : Module.Finite FX (jet2Filt6974 B J U (k + 1)) := jet2Filt6974_finite B J U (k + 1)
      have : IsNoetherian FX (jet2Filt6974 B J U (k + 1)) :=
        isNoetherian_of_isNoetherianRing_of_finite FX _
      have : Module.Finite FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
          Submodule FX Jet2) :=
        Module.Finite.of_injective (Submodule.inclusion inf_le_right) (Submodule.inclusion_injective inf_le_right)
      apply Submodule.finrank_mono
      refine inf_le_inf_left _ fun P hP e u hne => ?_
      have h := hP e u hne
      exact ⟨h.1, h.2.1, h.2.2.1, Nat.lt_succ_of_lt h.2.2.2⟩
    have hf0 : f 0 = 0 := by
      have hbot : (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U 0 :
          Submodule FX Jet2) = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro P hP
        apply MvPolynomial.ext; intro e; apply MvPolynomial.ext; intro u
        by_contra hne; have := (hP.2 e u (by simpa using hne)).2.2.2; omega
      dsimp only [f]; rw [hbot, finrank_bot]
    have hfTop : f (J + 1) = Module.finrank FX (evaluated2 Crt word m B J U W) := by
      dsimp only [f]
      have hle : evaluated2 Crt word m B J U W ≤ jet2Filt6974 B J U (J + 1) := by
        intro P hP e u hne
        exact evaluated2_le_jet2Filt Crt word hP e u hne
      rw [inf_eq_left.mpr hle]
    have hsum_tele : ∀ n, ∑ k ∈ Finset.range n, (f (k + 1) - f k) = f n - f 0 := by
      intro n; induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn]
        have h0n : f 0 ≤ f n := by
          clear ihn; induction n with
          | zero => exact le_rfl
          | succ r ihr => exact ihr.trans (hmono r)
        have hnn := hmono n; omega
    rw [hsum_tele (J + 1), hf0, Nat.sub_zero, hfTop]
  have hstep_zero (k W : ℕ) (hk : k < J + 1) (hW : W + 3 * h * k < Wmax) :
      Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
          Submodule FX Jet2) -
        Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k :
          Submodule FX Jet2) = 0 := by
    have heq : (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
        Submodule FX Jet2) =
        (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k : Submodule FX Jet2) := by
      apply le_antisymm
      · intro P hP
        refine ⟨hP.1, fun e u hne => ?_⟩
        have hb := hP.2 e u hne
        refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_⟩
        have he_supp : e ∈ P.support := MvPolynomial.mem_support_iff.mpr fun hz =>
          hne (by rw [hz]; simp)
        refine vanish_of_all_shifts G hJ k (by omega) P ?_ ?_ e he_supp
        · intro d hd
          have hne_d : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
          obtain ⟨v, hv⟩ : ∃ v, (P.coeff d).coeff v ≠ 0 := by
            by_contra! h0; apply hne_d; apply MvPolynomial.ext; intro v; simpa using h0 v
          have := (hP.2 d v hv).2.2.2; omega
        · intro r0 r1 hr
          have hmem := jet2DZ_iter_mem_evaluated2 Crt word r0 r1 hP.1
          exact hall_eval (W + 3 * h * (r0 + r1))
            (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _) hW) _ hmem
      · refine inf_le_inf_left _ fun P hP e u hne => ?_
        have h := hP e u hne; exact ⟨h.1, h.2.1, h.2.2.1, Nat.lt_succ_of_lt h.2.2.2⟩
    rw [heq, Nat.sub_self]
  have hsum_bc : ∑ k ∈ Finset.range (J + 1),
      k * ((jetExpFinset B J).filter (fun e => e 1 + e 2 = k)).card = sumJetBC2 B J := by
    unfold sumJetBC2
    have hpart : jetExpFinset B J =
        (Finset.range (J + 1)).biUnion (fun k => (jetExpFinset B J).filter (fun e => e 1 + e 2 = k)) := by
      ext e; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro he; have hr := (mem_jetExpFinset.mp he).2; unfold jetOrder2 at hr
        exact ⟨e 1 + e 2, by omega, he, rfl⟩
      · rintro ⟨_, _, he, _⟩; exact he
    conv_rhs => rw [hpart, Finset.sum_biUnion (by
      intro a _ b _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro e ha hb; exact hne ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_bound :
      ∑ W ∈ Finset.range Wmax, Module.finrank FX (evaluated2 Crt word m B J U W) ≤
        3 * h * K1_14.triangle U * sumJetBC2 B J := by
    calc ∑ W ∈ Finset.range Wmax, Module.finrank FX (evaluated2 Crt word m B J U W)
        = ∑ W ∈ Finset.range Wmax, ∑ k ∈ Finset.range (J + 1),
            (Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
                Submodule FX Jet2) -
              Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k :
                Submodule FX Jet2)) := Finset.sum_congr rfl fun W _ => hW_tele W
      _ = ∑ k ∈ Finset.range (J + 1), ∑ W ∈ Finset.range Wmax,
            (Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
                Submodule FX Jet2) -
              Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k :
                Submodule FX Jet2)) := Finset.sum_comm
      _ ≤ ∑ k ∈ Finset.range (J + 1),
            (3 * h * k) * (K1_14.triangle U *
              ((jetExpFinset B J).filter (fun e => e 1 + e 2 = k)).card) := by
            apply Finset.sum_le_sum; intro k hk
            have hkJ : k < J + 1 := Finset.mem_range.mp hk
            have hle_split : 3 * h * k ≤ Wmax :=
              (Nat.mul_le_mul_left (3 * h) (Nat.lt_succ_iff.mp hkJ)).trans hWsmall
            let tail := (Finset.range Wmax).filter (fun W => Wmax ≤ W + 3 * h * k)
            have hsum_eq : ∑ W ∈ Finset.range Wmax,
                (Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
                    Submodule FX Jet2) -
                  Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k :
                    Submodule FX Jet2)) =
                ∑ W ∈ tail,
                  (Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
                      Submodule FX Jet2) -
                    Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k :
                      Submodule FX Jet2)) := by
              rw [← Finset.sum_filter_add_sum_filter_not (Finset.range Wmax) (fun W => Wmax ≤ W + 3 * h * k)]
              have hz : ∑ W ∈ (Finset.range Wmax).filter (fun W => ¬ Wmax ≤ W + 3 * h * k),
                  (Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
                      Submodule FX Jet2) -
                    Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k :
                      Submodule FX Jet2)) = 0 := by
                apply Finset.sum_eq_zero; intro W hW
                exact hstep_zero k W hkJ (Nat.lt_of_not_ge (Finset.mem_filter.mp hW).2)
              rw [hz, add_zero]
            rw [hsum_eq]
            have hcard_tail : tail.card ≤ 3 * h * k := by
              have hsub : tail ⊆ Finset.Ico (Wmax - 3 * h * k) Wmax := by
                intro W hW; simp only [tail, Finset.mem_filter, Finset.mem_range] at hW
                simp only [Finset.mem_Ico]; omega
              exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
            refine (Finset.sum_le_sum fun W _ => finrank_jet2Filt6974_step B J U k _).trans ?_
            rw [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _ hcard_tail
      _ = 3 * h * K1_14.triangle U *
            ∑ k ∈ Finset.range (J + 1), k * ((jetExpFinset B J).filter (fun e => e 1 + e 2 = k)).card := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      _ = 3 * h * K1_14.triangle U * sumJetBC2 B J := by rw [hsum_bc]
  exact Nat.not_lt_of_ge hsum_bound hsup


end
end Koala6978.Order2Small
