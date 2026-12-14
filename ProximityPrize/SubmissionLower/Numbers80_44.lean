import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Order2PeelBridge
import ProximityPrize.SubmissionLower.Order2JacobianEscape

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6980.Numbers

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

theorem sumSlots2_60_17 : sumSlots2 60 17 = 4725 := by
  have h1 : sumSlots2 60 17 =
      sumRangeS (fun q => sumRangeS (fun r => slotCount2 q r) (min 17 (2 * q) + 1)) 61 := by
    rw [sumRangeS_eq]; unfold sumSlots2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumOrd2_60_17 : sumOrd2 60 17 = 51420 := by
  have h1 : sumOrd2 60 17 =
      sumRangeS (fun q => sumRangeS (fun r => slotCount2 q r * r) (min 17 (2 * q) + 1)) 61 := by
    rw [sumRangeS_eq]; unfold sumOrd2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumDeg2_60_17 : sumDeg2 60 17 = 161160 := by
  have h1 : sumDeg2 60 17 =
      sumRangeS (fun q => sumRangeS (fun r => slotCount2 q r * q) (min 17 (2 * q) + 1)) 61 := by
    rw [sumRangeS_eq]; unfold sumDeg2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem poleMoment2_60_17 : poleMoment2 60 17 = 6367440 := by
  have h1 : poleMoment2 60 17 =
      sumRangeS (fun q => (60 + 17 - q) * (60 - q) *
        sumRangeS (fun r => slotCount2 q r) (min 17 (2 * q) + 1)) 61 := by
    rw [sumRangeS_eq]; unfold poleMoment2 gradeCount2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel


theorem peel_44 : peelLB 2 44 60 17 = 62325 := by
  rw [peelLB_2_eq_fast]
  decide +kernel
end ComputableMoments6974
end Koala6980.Numbers
